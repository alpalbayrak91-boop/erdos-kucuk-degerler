#!/usr/bin/env python3
"""
Independent Zero-Trust Verifier for STRAT-25D455FAB3 (v29)
Shannon C7^5 (>=368 target) & Ramsey R(3,10; 40) Live Colab High-RAM Witnesses.
Written independently of the solver scripts.
"""

import argparse
import hashlib
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_DIR = ROOT / "data" / "verified_witnesses"
SHANNON_JSON = DATA_DIR / "strat_25d455fab3_shannon_c7_5_v29_colab_live.json"
RAMSEY_JSON = DATA_DIR / "strat_25d455fab3_ramsey_r3_10_v29_colab_live.json"


def check_sha256_receipt(json_path: pathlib.Path) -> tuple[bool, str]:
    sha_path = pathlib.Path(str(json_path) + ".sha256")
    if not json_path.exists() or not sha_path.exists():
        return False, f"missing_file_or_receipt:{json_path.name}"
    expected = sha_path.read_text(encoding="utf-8").strip().split()[0]
    actual = hashlib.sha256(json_path.read_bytes()).hexdigest()
    return (expected == actual), f"expected={expected} actual={actual}"


def verify_shannon_independent(codewords: list[list[int]]) -> dict:
    if not isinstance(codewords, list) or len(codewords) == 0:
        return {"ok": False, "reason": "empty_codewords"}
    seen = set()
    for cw in codewords:
        if not isinstance(cw, list) or len(cw) != 5:
            return {"ok": False, "reason": "bad_tuple_len"}
        if any((not isinstance(x, int) or isinstance(x, bool) or x < 0 or x >= 7) for x in cw):
            return {"ok": False, "reason": "coord_out_of_range"}
        t = tuple(cw)
        if t in seen:
            return {"ok": False, "reason": "duplicate_codeword"}
        seen.add(t)

    pts = sorted(seen)
    n = len(pts)
    conflicts = 0
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            adj = True
            for k in range(5):
                d = abs(a[k] - b[k])
                if d > 3:
                    d = 7 - d
                if d > 1:
                    adj = False
                    break
            if adj:
                conflicts += 1

    box_counts = bytearray(16807)
    deltas = [
        (d0, d1, d2, d3, d4)
        for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1)
        for d3 in (0, 1) for d4 in (0, 1)
    ]
    for a0, a1, a2, a3, a4 in pts:
        for d0, d1, d2, d3, d4 in deltas:
            idx = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
            box_counts[idx] += 1
    clique_violations = sum(1 for c in box_counts if c > 1)

    canon = json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")
    return {
        "ok": (conflicts == 0 and clique_violations == 0),
        "size": n,
        "conflicts": conflicts,
        "clique_violations": clique_violations,
        "theta_lb": round(n ** 0.2, 8),
        "codewords_sha256": hashlib.sha256(canon).hexdigest(),
    }


def verify_ramsey_independent(adj_masks: list[int]) -> dict:
    if not isinstance(adj_masks, list) or len(adj_masks) != 40:
        return {"ok": False, "reason": "bad_n"}
    for i in range(40):
        if not isinstance(adj_masks[i], int) or isinstance(adj_masks[i], bool) or adj_masks[i] < 0 or adj_masks[i] >= (1 << 40):
            return {"ok": False, "reason": "bad_mask"}
        if (adj_masks[i] >> i) & 1:
            return {"ok": False, "reason": "self_loop"}
        for j in range(i + 1, 40):
            if ((adj_masks[i] >> j) & 1) != ((adj_masks[j] >> i) & 1):
                return {"ok": False, "reason": "asymmetric"}

    degs = [m.bit_count() for m in adj_masks]
    edges = sum(degs) // 2
    tri = 0
    for i in range(40):
        for j in range(i + 1, 40):
            if (adj_masks[i] >> j) & 1:
                tri += ((adj_masks[i] & adj_masks[j]) >> (j + 1)).bit_count()

    if tri > 0:
        canon = json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")
        return {
            "ok": False,
            "reason": "has_triangles",
            "n": 40,
            "edges": edges,
            "min_deg": min(degs),
            "max_deg": max(degs),
            "triangles": tri,
            "exact_I10": None,
            "adj_sha256": hashlib.sha256(canon).hexdigest(),
        }

    all_mask = (1 << 40) - 1
    non_adj = [((~adj_masks[i]) & all_mask) & ~(1 << i) for i in range(40)]
    i10_count = 0

    def dfs(cand: int, depth: int):
        nonlocal i10_count
        need = 10 - depth
        if cand.bit_count() < need:
            return
        if need == 2:
            c2 = cand
            while c2:
                lsb = c2 & -c2
                v = lsb.bit_length() - 1
                c2 ^= lsb
                i10_count += (c2 & non_adj[v]).bit_count()
            return
        c = cand
        while c:
            if c.bit_count() < need:
                break
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            dfs(c & non_adj[v], depth + 1)

    dfs(all_mask, 0)
    canon = json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")
    return {
        "ok": True,
        "n": 40,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": 0,
        "exact_I10": i10_count,
        "adj_sha256": hashlib.sha256(canon).hexdigest(),
    }


def run_self_tests() -> bool:
    # 1. Adjacent pair in C7^5 must fail
    r1 = verify_shannon_independent([[0, 0, 0, 0, 0], [0, 1, 0, 6, 0]])
    if r1["ok"] or r1["conflicts"] != 1 or r1["clique_violations"] <= 0:
        raise RuntimeError(f"self_test_1_failed: {r1}")

    # 2. Duplicate codeword must fail
    r2 = verify_shannon_independent([[0, 0, 0, 0, 0], [0, 0, 0, 0, 0]])
    if r2["ok"] or r2["reason"] != "duplicate_codeword":
        raise RuntimeError(f"self_test_2_failed: {r2}")

    # 3. Triangle in Ramsey 40-graph must fail
    bad_rm = [0] * 40
    for u, v in ((0, 1), (1, 2), (0, 2)):
        bad_rm[u] |= (1 << v)
        bad_rm[v] |= (1 << u)
    r3 = verify_ramsey_independent(bad_rm)
    if r3["ok"] or r3["triangles"] != 1:
        raise RuntimeError(f"self_test_3_failed: {r3}")

    # 4. Asymmetric adjacency must fail
    bad_asym = [0] * 40
    bad_asym[0] = 1 << 1
    r4 = verify_ramsey_independent(bad_asym)
    if r4["ok"] or r4["reason"] != "asymmetric":
        raise RuntimeError(f"self_test_4_failed: {r4}")

    return True


def verify_live_files() -> dict:
    sh_sha_ok, sh_sha_msg = check_sha256_receipt(SHANNON_JSON)
    rm_sha_ok, rm_sha_msg = check_sha256_receipt(RAMSEY_JSON)

    sh_data = json.loads(SHANNON_JSON.read_text(encoding="utf-8"))
    rm_data = json.loads(RAMSEY_JSON.read_text(encoding="utf-8"))

    sh_ver = verify_shannon_independent(sh_data["best_witness_codewords"])
    rm_deg9_ver = verify_ramsey_independent(rm_data["best_deg9_adj_masks"])
    rm_any_ver = verify_ramsey_independent(rm_data["best_unrestricted_adj_masks"])

    sh_match = (
        sh_ver["ok"]
        and sh_ver["size"] == sh_data["best_witness_verification"]["size"]
        and sh_ver["codewords_sha256"] == sh_data["best_witness_verification"]["codewords_sha256"]
    )
    rm_deg9_match = (
        rm_deg9_ver["ok"]
        and rm_deg9_ver["max_deg"] <= 9
        and rm_deg9_ver["edges"] == rm_data["best_deg9_verification"]["edges"]
        and rm_deg9_ver["exact_I10"] == rm_data["best_deg9_verification"]["exact_I10"]
        and rm_deg9_ver["adj_sha256"] == rm_data["best_deg9_verification"]["adj_sha256"]
    )
    rm_any_match = (
        rm_any_ver["ok"]
        and rm_any_ver["edges"] == rm_data["best_unrestricted_verification"]["edges"]
        and rm_any_ver["exact_I10"] == rm_data["best_unrestricted_verification"]["exact_I10"]
        and rm_any_ver["adj_sha256"] == rm_data["best_unrestricted_verification"]["adj_sha256"]
    )

    rr_fixed = rm_data.get("stage1_cpp_pt_tunnel_rr", {}).get("ruin_and_recreate_cycles", 0) > 0
    st100_ok = bool(rm_data.get("stage1_cpp_pt_tunnel_rr", {}).get("self_test_100_i10_tri_passed", False))

    all_ok = all([sh_sha_ok, rm_sha_ok, sh_match, rm_deg9_match, rm_any_match, rr_fixed, st100_ok])
    return {
        "all_checks_passed": all_ok,
        "shannon_sha256_ok": sh_sha_ok,
        "ramsey_sha256_ok": rm_sha_ok,
        "shannon_independent_ver": sh_ver,
        "ramsey_deg9_independent_ver": rm_deg9_ver,
        "ramsey_any_independent_ver": rm_any_ver,
        "v29_ruin_and_recreate_active": rr_fixed,
        "v29_self_test_100_passed": st100_ok,
        "shannon_sha_msg": sh_sha_msg,
        "ramsey_sha_msg": rm_sha_msg,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--verify", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        run_self_tests()
        print("SELF_TEST_4_OF_4_OK")
    if args.verify:
        res = verify_live_files()
        print(json.dumps(res, indent=2))
        if not res["all_checks_passed"]:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
