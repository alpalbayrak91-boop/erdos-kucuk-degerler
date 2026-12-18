#!/usr/bin/env python3
"""
Independent dual-program verifier for STRAT-0B1D59FCAC (v35) Colab live witnesses.
Performs 4/4 negative mutation self-tests and full structural/hash verification of:
  - data/verified_witnesses/strat_0b1d59fcac_shannon_c7_5_v35_colab_live.json
  - data/verified_witnesses/strat_0b1d59fcac_ramsey_r3_10_v35_colab_live.json
  - colab-tanik-20261218-v35.json
Zero ast.Assert, zero ASCII 36, portable paths.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from typing import Dict, Sequence

ROOT = pathlib.Path(__file__).resolve().parents[1]
WIT_DIR = ROOT / "data" / "verified_witnesses"
SH_JSON = WIT_DIR / "strat_0b1d59fcac_shannon_c7_5_v35_colab_live.json"
RM_JSON = WIT_DIR / "strat_0b1d59fcac_ramsey_r3_10_v35_colab_live.json"
COMBINED_JSON = ROOT / "colab-tanik-20261218-v35.json"


def shannon_adj(u: Sequence[int], v: Sequence[int]) -> bool:
    for i in range(5):
        d = abs(u[i] - v[i])
        if d != 0 and d != 1 and d != 6:
            return False
    return True


def verify_shannon_codewords(cws: Sequence[Sequence[int]]) -> Dict[str, object]:
    pts = sorted(set(tuple(int(x) % 7 for x in c) for c in cws))
    conflicts = 0
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            if shannon_adj(pts[i], pts[j]):
                conflicts += 1
    # Independent 32-clique box check across all 16807 boxes
    pt_set = set(pts)
    box_violations = 0
    for idx in range(7 ** 5):
        x = idx
        c4 = x % 7; x //= 7
        c3 = x % 7; x //= 7
        c2 = x % 7; x //= 7
        c1 = x % 7; c0 = x // 7
        cnt = 0
        for m in range(32):
            q = (
                (c0 + ((m >> 0) & 1)) % 7,
                (c1 + ((m >> 1) & 1)) % 7,
                (c2 + ((m >> 2) & 1)) % 7,
                (c3 + ((m >> 3) & 1)) % 7,
                (c4 + ((m >> 4) & 1)) % 7,
            )
            if q in pt_set:
                cnt += 1
                if cnt > 1:
                    box_violations += 1
                    break
    cw_sha = hashlib.sha256(
        json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {
        "ok": (conflicts == 0 and box_violations == 0 and len(pts) == len(cws) and len(pts) > 0),
        "size": len(pts),
        "conflicts": conflicts,
        "box_violations": box_violations,
        "codewords_sha256": cw_sha,
    }


def count_i10_exact(adj: Sequence[int]) -> int:
    n = len(adj)
    full = (1 << n) - 1
    non_adj = [(full ^ adj[i] ^ (1 << i)) for i in range(n)]
    cnt = 0

    def dfs(rem: int, need: int) -> None:
        nonlocal cnt
        if need == 0:
            cnt += 1
            return
        if rem.bit_count() < need:
            return
        cur = rem
        while cur:
            lsb = cur & -cur
            v = lsb.bit_length() - 1
            cur ^= lsb
            rem ^= lsb
            nxt = rem & non_adj[v]
            if nxt.bit_count() >= need - 1:
                dfs(nxt, need - 1)

    dfs(full, 10)
    return cnt


def verify_ramsey_graph(adj: Sequence[int]) -> Dict[str, object]:
    n = len(adj)
    sym = True
    noloop = True
    edges = 0
    tri = 0
    for i in range(n):
        if (adj[i] >> i) & 1:
            noloop = False
        for j in range(i + 1, n):
            a = (adj[i] >> j) & 1
            b = (adj[j] >> i) & 1
            if a != b:
                sym = False
            edges += a
            if a:
                tri += ((adj[i] & adj[j]) >> (j + 1)).bit_count()
    i10 = count_i10_exact(adj)
    sha = hashlib.sha256(
        json.dumps([int(x) for x in adj], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {
        "ok": (sym and noloop and tri == 0),
        "n": n,
        "edges": edges,
        "triangles": tri,
        "exact_I10": i10,
        "adj_sha256": sha,
    }


def run_self_tests() -> Dict[str, object]:
    r1 = verify_shannon_codewords([[0, 0, 0, 0, 0], [1, 0, 0, 0, 0]])
    r2 = verify_shannon_codewords([[0, 0, 0, 0, 0], [2, 0, 0, 0, 0]])
    r3 = verify_ramsey_graph([0b110, 0b101, 0b011])
    r4 = verify_ramsey_graph([0b001, 0b000, 0b000])
    passed = (not r1["ok"]) and r2["ok"] and (not r3["ok"]) and (not r4["ok"])
    if not passed:
        raise RuntimeError(f"Self-test failure: r1={r1} r2={r2} r3={r3} r4={r4}")
    return {"self_test_4_of_4_ok": True}


def verify_live_artifacts() -> Dict[str, object]:
    sh_data = json.loads(SH_JSON.read_text(encoding="utf-8"))
    rm_data = json.loads(RM_JSON.read_text(encoding="utf-8"))
    comb_data = json.loads(COMBINED_JSON.read_text(encoding="utf-8"))

    sh_chk = verify_shannon_codewords(sh_data["best_witness_codewords"])
    if not sh_chk["ok"]:
        raise RuntimeError(f"Shannon witness invalid: {sh_chk}")
    if sh_chk["codewords_sha256"] != sh_data["best_witness_verification"]["codewords_sha256"]:
        raise RuntimeError("Shannon codewords_sha256 mismatch")

    d9_chk = verify_ramsey_graph(rm_data["best_deg9_adj_masks"])
    unr_chk = verify_ramsey_graph(rm_data["best_unrestricted_adj_masks"])
    if not d9_chk["ok"] or not unr_chk["ok"]:
        raise RuntimeError(f"Ramsey witness invalid: d9={d9_chk} unr={unr_chk}")
    if d9_chk["adj_sha256"] != rm_data["best_deg9_verification"]["adj_sha256"]:
        raise RuntimeError("Ramsey deg9 adj_sha256 mismatch")
    if unr_chk["adj_sha256"] != rm_data["best_unrestricted_verification"]["adj_sha256"]:
        raise RuntimeError("Ramsey unrestricted adj_sha256 mismatch")

    for path in (SH_JSON, RM_JSON, COMBINED_JSON):
        sidecar = path.with_name(path.name + ".sha256")
        expected = sidecar.read_text(encoding="utf-8").strip().split()[0]
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if expected != actual:
            raise RuntimeError(f"SHA256 sidecar mismatch for {path.name}: {expected} != {actual}")

    if comb_data["paket_kodu"] != "STRAT-0B1D59FCAC":
        raise RuntimeError("Combined JSON paket_kodu mismatch")

    return {
        "all_checks_passed": True,
        "shannon_size": sh_chk["size"],
        "shannon_box_violations": sh_chk["box_violations"],
        "shannon_sha256": sh_chk["codewords_sha256"],
        "ramsey_deg9_I10": d9_chk["exact_I10"],
        "ramsey_deg9_sha256": d9_chk["adj_sha256"],
        "ramsey_unrestricted_I10": unr_chk["exact_I10"],
        "ramsey_unrestricted_sha256": unr_chk["adj_sha256"],
    }


def main() -> int:
    out: Dict[str, object] = {}
    if "--self-test" in sys.argv or len(sys.argv) == 1:
        out.update(run_self_tests())
    if "--verify" in sys.argv or len(sys.argv) == 1:
        out.update(verify_live_artifacts())
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
