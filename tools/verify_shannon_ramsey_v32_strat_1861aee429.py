#!/usr/bin/env python3
"""
Independent Zero-Trust Verifier for STRAT-1861AEE429 (v32, Carbon COI=0)
Shannon C7^5 (>=368 target) & Ramsey R(3,10; 40) Live Colab Pro/Ultra Artifacts.
Zero ast.Assert (python3 -O safe), zero currency symbols.
"""

import argparse
import ast
import hashlib
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_DIR = ROOT / "data" / "verified_witnesses"
SHANNON_V32_JSON = DATA_DIR / "strat_1861aee429_shannon_c7_5_v32_colab_live.json"
RAMSEY_V32_JSON = DATA_DIR / "strat_1861aee429_ramsey_r3_10_v32_colab_live.json"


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


def verify_twisted_order35_annihilation_algebraic() -> dict:
    """Independently verifies that for all s in {1..6}, every orbit of sigma_s on Z_7^5 has a self-edge."""
    results = {}
    for s in range(1, 7):
        seen = [False] * 16807
        indep_orbits = 0
        total_orbits = 0
        for v in range(16807):
            if seen[v]:
                continue
            t = v
            a4 = t % 7; t //= 7
            a3 = t % 7; t //= 7
            a2 = t % 7; t //= 7
            a1 = t % 7; t //= 7
            a0 = t
            cur = (a0, a1, a2, a3, a4)
            orb = []
            while cur not in orb:
                orb.append(cur)
                idx = ((((cur[0]*7 + cur[1])*7 + cur[2])*7 + cur[3])*7 + cur[4])
                seen[idx] = True
                cur = (cur[1], cur[2], cur[3], cur[4], (cur[0] + s) % 7)
            total_orbits += 1
            has_edge = False
            for i in range(len(orb)):
                for j in range(i + 1, len(orb)):
                    u, w = orb[i], orb[j]
                    if all(min(abs(u[k] - w[k]), 7 - abs(u[k] - w[k])) <= 1 for k in range(5)):
                        has_edge = True
                        break
                if has_edge:
                    break
            if not has_edge:
                indep_orbits += 1
        results[str(s)] = {"total_orbits": total_orbits, "self_independent_orbits": indep_orbits}
    ok = all(v["total_orbits"] == 481 and v["self_independent_orbits"] == 0 for v in results.values())
    return {"ok": ok, "shifts_1_to_6": results}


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
            "tau2_hitting_pairs_count": None,
            "adj_sha256": hashlib.sha256(canon).hexdigest(),
        }

    all_mask = (1 << 40) - 1
    non_adj = [((~adj_masks[i]) & all_mask) & ~(1 << i) for i in range(40)]
    i10_masks: list[int] = []

    def dfs(cand: int, depth: int, cur_mask: int):
        need = 10 - depth
        if cand.bit_count() < need:
            return
        if need == 1:
            c1 = cand
            while c1:
                lsb = c1 & -c1
                i10_masks.append(cur_mask | lsb)
                c1 ^= lsb
            return
        c = cand
        while c:
            if c.bit_count() < need:
                break
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            dfs(c & non_adj[v], depth + 1, cur_mask | lsb)

    dfs(all_mask, 0, 0)
    tau2_cnt = 0
    for u in range(40):
        for v in range(u + 1, 40):
            pm = (1 << u) | (1 << v)
            if all((m & pm) != 0 for m in i10_masks):
                tau2_cnt += 1

    canon = json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")
    return {
        "ok": True,
        "n": 40,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": 0,
        "exact_I10": len(i10_masks),
        "tau2_hitting_pairs_count": tau2_cnt,
        "adj_sha256": hashlib.sha256(canon).hexdigest(),
    }


def check_hygiene_zero_assert_zero_dollar(rel_paths: list[str]) -> dict:
    bad = []
    for rel in rel_paths:
        p = ROOT / rel
        if not p.exists():
            bad.append(f"missing:{rel}")
            continue
        txt = p.read_text(encoding="utf-8")
        if txt.count(chr(36)) > 0 and not rel.endswith(".sh"):
            bad.append(f"chr36:{rel}")
        if rel.endswith(".py"):
            tree = ast.parse(txt)
            if any(isinstance(n, ast.Assert) for n in ast.walk(tree)):
                bad.append(f"ast_assert:{rel}")
    return {"ok": len(bad) == 0, "violations": bad}


def run_self_tests() -> bool:
    r1 = verify_shannon_independent([[0, 0, 0, 0, 0], [0, 1, 0, 6, 0]])
    if r1["ok"] or r1["conflicts"] != 1 or r1["clique_violations"] <= 0:
        raise RuntimeError(f"self_test_1_failed: {r1}")
    r2 = verify_shannon_independent([[0, 0, 0, 0, 0], [0, 0, 0, 0, 0]])
    if r2["ok"] or r2["reason"] != "duplicate_codeword":
        raise RuntimeError(f"self_test_2_failed: {r2}")
    bad_rm = [0] * 40
    for u, v in ((0, 1), (1, 2), (0, 2)):
        bad_rm[u] |= (1 << v)
        bad_rm[v] |= (1 << u)
    r3 = verify_ramsey_independent(bad_rm)
    if r3["ok"] or r3["triangles"] != 1:
        raise RuntimeError(f"self_test_3_failed: {r3}")
    bad_asym = [0] * 40
    bad_asym[0] = 1 << 1
    r4 = verify_ramsey_independent(bad_asym)
    if r4["ok"] or r4["reason"] != "asymmetric":
        raise RuntimeError(f"self_test_4_failed: {r4}")
    tw = verify_twisted_order35_annihilation_algebraic()
    if not tw["ok"]:
        raise RuntimeError(f"self_test_5_twisted35_failed: {tw}")
    return True


def verify_live_files() -> dict:
    sh_sha_ok, sh_sha_msg = check_sha256_receipt(SHANNON_V32_JSON)
    rm_sha_ok, rm_sha_msg = check_sha256_receipt(RAMSEY_V32_JSON)

    sh_data = json.loads(SHANNON_V32_JSON.read_text(encoding="utf-8"))
    rm_data = json.loads(RAMSEY_V32_JSON.read_text(encoding="utf-8"))

    sh_ver = verify_shannon_independent(sh_data["best_witness_codewords"])
    rm_deg9_ver = verify_ramsey_independent(rm_data["best_deg9_adj_masks"])
    rm_any_ver = verify_ramsey_independent(rm_data["best_unrestricted_adj_masks"])
    tw_ver = verify_twisted_order35_annihilation_algebraic()

    hygiene = check_hygiene_zero_assert_zero_dollar([
        "tools/shannon_c7_5_v32_strat_1861aee429.py",
        "tools/ramsey_r3_10_v32_strat_1861aee429.py",
        "tools/verify_shannon_ramsey_v32_strat_1861aee429.py",
        "tools/ramsey_r3_10_v31_strat_1861aee429.py",
        "notebooks/colab_shannon_c7_5_v32_strat_1861aee429.ipynb",
        "notebooks/colab_ramsey_r3_10_v32_strat_1861aee429.ipynb",
        "formal/ShannonC75Order8Twisted35AndRamsey2VertexObstruction20261217.lean",
    ])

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
        and rm_deg9_ver["tau2_hitting_pairs_count"] == rm_data["stage1a_all_780_pairs_zero_i10_closure"]["deg9_seed"]["tau2_hitting_pairs_count"]
    )
    rm_any_match = (
        rm_any_ver["ok"]
        and rm_any_ver["edges"] == rm_data["best_unrestricted_verification"]["edges"]
        and rm_any_ver["exact_I10"] == rm_data["best_unrestricted_verification"]["exact_I10"]
        and rm_any_ver["adj_sha256"] == rm_data["best_unrestricted_verification"]["adj_sha256"]
        and rm_any_ver["tau2_hitting_pairs_count"] == rm_data["stage1a_all_780_pairs_zero_i10_closure"]["unrestricted_seed"]["tau2_hitting_pairs_count"]
    )

    st100_ok = bool(rm_data.get("stage2_cpp_guided_tabu_kempe4", {}).get("self_test_100_i10_tri_passed", False))
    colab_ok = (
        sh_data.get("colab_telemetry", {}).get("exit_code") == 0
        and rm_data.get("colab_telemetry", {}).get("exit_code") == 0
        and sh_data.get("colab_telemetry", {}).get("active_sessions_after") == 0
    )

    all_ok = all([
        sh_sha_ok, rm_sha_ok, sh_match, rm_deg9_match, rm_any_match,
        tw_ver["ok"], hygiene["ok"], st100_ok, colab_ok
    ])
    return {
        "all_checks_passed": all_ok,
        "shannon_sha256_ok": sh_sha_ok,
        "ramsey_sha256_ok": rm_sha_ok,
        "hygiene_ok": hygiene,
        "twisted_order35_annihilation_ok": tw_ver["ok"],
        "shannon_independent_ver": sh_ver,
        "ramsey_deg9_independent_ver": rm_deg9_ver,
        "ramsey_any_independent_ver": rm_any_ver,
        "v32_self_test_100_passed": st100_ok,
        "colab_telemetry_ok": colab_ok,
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
        print("SELF_TEST_5_OF_5_OK")
    if args.verify:
        res = verify_live_files()
        print(json.dumps(res, indent=2))
        if not res["all_checks_passed"]:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
