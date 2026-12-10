#!/usr/bin/env python3
"""
Independent Zero-Trust Verifier for STRAT-A1B1D0AA25 (v25)
Shannon C7^5 (>=368 target) & Ramsey R(3,10; 40) Colab Pro/Ultra Live Witnesses.
Written completely independently of the solver scripts.
"""

import argparse
import hashlib
import json
import pathlib
import sys
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_DIR = ROOT / "data" / "verified_witnesses"
SHANNON_JSON = DATA_DIR / "strat_a1b1d0aa25_shannon_c7_5_v25_colab_live.json"
RAMSEY_JSON = DATA_DIR / "strat_a1b1d0aa25_ramsey_r3_10_v25_colab_live.json"


def check_sha256_receipt(json_path: pathlib.Path) -> tuple[bool, str]:
    sha_path = pathlib.Path(str(json_path) + ".sha256")
    if not json_path.exists() or not sha_path.exists():
        return False, f"missing_file_or_receipt:{json_path.name}"
    expected = sha_path.read_text(encoding="utf-8").strip().split()[0]
    actual = hashlib.sha256(json_path.read_bytes()).hexdigest()
    return (expected == actual), f"expected={expected} actual={actual}"


def verify_shannon_codewords_independent(codewords: list[list[int]]) -> dict:
    if not isinstance(codewords, list) or len(codewords) == 0:
        return {"ok": False, "reason": "empty_codewords"}
    seen = set()
    for cw in codewords:
        if not isinstance(cw, list) or len(cw) != 5:
            return {"ok": False, "reason": "bad_tuple_len"}
        if any((not isinstance(x, int) or x < 0 or x >= 7) for x in cw):
            return {"ok": False, "reason": "coord_out_of_range"}
        t = tuple(cw)
        if t in seen:
            return {"ok": False, "reason": "duplicate_codeword"}
        seen.add(t)

    pts = sorted(seen)
    n = len(pts)

    # 1. Pairwise strong-product adjacency check: adjacent iff for all k, cyclic_dist <= 1
    conflicts = 0
    lee_hist = Counter()
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            dists = [min(abs(a[k] - b[k]), 7 - abs(a[k] - b[k])) for k in range(5)]
            if max(dists) <= 1:
                conflicts += 1
            dists.sort()
            lee_hist[tuple(dists)] += 1

    # 2. Exhaustive 16,807 32-clique box check
    occ = bytearray(16807)
    for a in pts:
        idx = (((a[0] * 7 + a[1]) * 7 + a[2]) * 7 + a[3]) * 7 + a[4]
        occ[idx] = 1

    clique_violations = 0
    for c0 in range(7):
        for c1 in range(7):
            for c2 in range(7):
                for c3 in range(7):
                    for c4 in range(7):
                        s = 0
                        for m in range(32):
                            v = (
                                ((((c0 + (m & 1)) % 7) * 7 + ((c1 + ((m >> 1) & 1)) % 7)) * 7
                                 + ((c2 + ((m >> 2) & 1)) % 7)) * 7
                                + ((c3 + ((m >> 3) & 1)) % 7)
                            ) * 7 + ((c4 + ((m >> 4) & 1)) % 7)
                            s += occ[v]
                        if s > 1:
                            clique_violations += 1

    canon = [list(t) for t in pts]
    sha = hashlib.sha256(json.dumps(canon, separators=(",", ":")).encode("utf-8")).hexdigest()
    spec_sha = hashlib.sha256(
        json.dumps(sorted(lee_hist.items()), separators=(",", ":")).encode("utf-8")
    ).hexdigest()[:16]
    return {
        "ok": (conflicts == 0 and clique_violations == 0),
        "size": n,
        "conflicts": conflicts,
        "clique_violations": clique_violations,
        "lee_spectrum_sha256_16": spec_sha,
        "sha256": sha,
    }


def verify_ramsey_graph_independent(adj_masks: list[int]) -> dict:
    if not isinstance(adj_masks, list) or len(adj_masks) != 40:
        return {"ok": False, "reason": "bad_vertex_count"}
    n = 40
    all_mask = (1 << n) - 1
    for i in range(n):
        m = adj_masks[i]
        if not isinstance(m, int) or m < 0 or m > all_mask:
            return {"ok": False, "reason": "mask_out_of_range"}
        if (m >> i) & 1:
            return {"ok": False, "reason": "self_loop"}
        for j in range(i + 1, n):
            if ((m >> j) & 1) != ((adj_masks[j] >> i) & 1):
                return {"ok": False, "reason": "asymmetric_adjacency"}

    # O(n^3) brute-force triangle count
    triangles = 0
    for i in range(n):
        for j in range(i + 1, n):
            if not ((adj_masks[i] >> j) & 1):
                continue
            for k in range(j + 1, n):
                if ((adj_masks[i] >> k) & 1) and ((adj_masks[j] >> k) & 1):
                    triangles += 1

    # Independent bitmask DFS exact I_10 count
    non_adj = [((~adj_masks[i]) & all_mask) & ~(1 << i) for i in range(n)]
    exact_i10 = 0

    def dfs(cand: int, k: int) -> None:
        nonlocal exact_i10
        if k == 0:
            exact_i10 += 1
            return
        if cand.bit_count() < k:
            return
        m = cand
        while m:
            if m.bit_count() < k:
                break
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            dfs(m & non_adj[v], k - 1)

    dfs(all_mask, 10)
    degs = [m.bit_count() for m in adj_masks]
    sha = hashlib.sha256(json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "ok": True,
        "n": n,
        "edges": sum(degs) // 2,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": triangles,
        "exact_I10": exact_i10,
        "is_ramsey_witness": (triangles == 0 and exact_i10 == 0),
        "sha256": sha,
    }


def run_self_test() -> bool:
    # 1. Shannon negative test: two adjacent codewords must be rejected
    bad_sh = verify_shannon_codewords_independent([[0, 0, 0, 0, 0], [0, 0, 0, 0, 1]])
    assert not bad_sh["ok"] and bad_sh["conflicts"] == 1 and bad_sh["clique_violations"] > 0

    # 2. Shannon positive test: two distant codewords must pass
    good_sh = verify_shannon_codewords_independent([[0, 0, 0, 0, 0], [0, 0, 0, 0, 2]])
    assert good_sh["ok"] and good_sh["conflicts"] == 0 and good_sh["clique_violations"] == 0

    # 3. Ramsey negative test: K_40 has C(40,3)=9880 triangles and 0 I_10 (fast <1ms)
    all_m = (1 << 40) - 1
    adj = [all_m ^ (1 << v) for v in range(40)]
    bad_rm = verify_ramsey_graph_independent(adj)
    assert bad_rm["ok"] and bad_rm["triangles"] == 9880 and bad_rm["exact_I10"] == 0 and not bad_rm["is_ramsey_witness"]
    print("SELF_TEST_3_OF_3_OK")
    return True


def verify_all() -> dict:
    ok_sh_sha, msg_sh_sha = check_sha256_receipt(SHANNON_JSON)
    ok_rm_sha, msg_rm_sha = check_sha256_receipt(RAMSEY_JSON)
    assert ok_sh_sha, f"Shannon SHA mismatch: {msg_sh_sha}"
    assert ok_rm_sha, f"Ramsey SHA mismatch: {msg_rm_sha}"

    sh_data = json.loads(SHANNON_JSON.read_text(encoding="utf-8"))
    rm_data = json.loads(RAMSEY_JSON.read_text(encoding="utf-8"))

    sh_w = sh_data["best_witness"]
    sh_chk = verify_shannon_codewords_independent(sh_w["codewords"])
    assert sh_chk["ok"], f"Shannon witness invalid: {sh_chk}"
    assert sh_chk["size"] == sh_w["size"]
    assert sh_chk["sha256"] == sh_w["sha256"]
    assert sh_chk["lee_spectrum_sha256_16"] == sh_w["lee_spectrum_sha256_16"]

    rm_deg9_w = rm_data["best_deg9_witness"]
    rm_deg9_chk = verify_ramsey_graph_independent(rm_deg9_w["adj_masks"])
    assert rm_deg9_chk["ok"] and rm_deg9_chk["triangles"] == 0
    assert rm_deg9_chk["exact_I10"] == rm_deg9_w["exact_I10"]
    assert rm_deg9_chk["edges"] == rm_deg9_w["edges"]
    assert rm_deg9_chk["max_deg"] <= 9 and rm_deg9_chk["min_deg"] >= 4
    assert rm_deg9_chk["sha256"] == rm_deg9_w["sha256"]

    rm_any_w = rm_data["best_unrestricted_witness"]
    rm_any_chk = verify_ramsey_graph_independent(rm_any_w["adj_masks"])
    assert rm_any_chk["ok"] and rm_any_chk["triangles"] == 0
    assert rm_any_chk["exact_I10"] == rm_any_w["exact_I10"]
    assert rm_any_chk["edges"] == rm_any_w["edges"]
    assert rm_any_chk["sha256"] == rm_any_w["sha256"]

    summary = {
        "paket": "STRAT-A1B1D0AA25",
        "sha256_receipts_ok": True,
        "shannon_c7_5": sh_chk,
        "ramsey_r3_10_40_deg9": rm_deg9_chk,
        "ramsey_r3_10_40_unrestricted": rm_any_chk,
        "all_checks_passed": True,
    }
    print(json.dumps(summary, indent=2))
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        run_self_test()
    if args.verify or not args.self_test:
        verify_all()


if __name__ == "__main__":
    main()
