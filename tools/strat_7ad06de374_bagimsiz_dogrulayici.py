#!/usr/bin/env python3
"""Zero-trust independent verifier recovered and hardened from STRAT-7AD06DE374.

Zero external dependencies (Python stdlib only, KURAL-9 independent auditor).
Provides:
  - verify_c7_5_codewords: exact O(N^2) mod-7 pairwise independence verifier.
  - exact_ostergard_max_independent_set: Ostergard (2002) exact branch-and-bound MIS.
  - verify_ramsey_r3_10_matrix: exact K_3-free and alpha(G) <= 9 verifier.
  - harvest_violated_10_indep_sets_permuted: bug-fixed randomized-order I_10 harvester
    (fixes unused `perm` list bug found in the original STRAT-7AD06DE374 draft).
  - verify_live_v23_bundles: cross-checks the live Colab v23 witness bundles in
    data/verified_witnesses/ using completely independent algorithms.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import random
import unittest
from typing import Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LIVE_SHANNON_JSON = (
    REPO_ROOT / "data" / "verified_witnesses" / "strat_7ad06de374_shannon_c7_5_v23_colab_live.json"
)
LIVE_RAMSEY_JSON = (
    REPO_ROOT / "data" / "verified_witnesses" / "strat_7ad06de374_ramsey_r3_10_v23_colab_live.json"
)


def verify_c7_5_codewords(
    codewords: Sequence[Sequence[int]],
    min_required: int = 368,
) -> Dict[str, object]:
    """C_7^5 bagimsiz kume tanigini ham mod-7 aritmetigi ile O(N^2) tam dogrular."""
    if not isinstance(codewords, list):
        return {"valid": False, "reason": "CODEWORDS_NOT_LIST"}

    parsed: List[Tuple[int, int, int, int, int]] = []
    for idx, w in enumerate(codewords):
        if not isinstance(w, (list, tuple)) or len(w) != 5:
            return {"valid": False, "reason": f"BAD_TUPLE_LEN_AT_{idx}"}
        if any((not isinstance(c, int)) or isinstance(c, bool) or c < 0 or c > 6 for c in w):
            return {"valid": False, "reason": f"OUT_OF_RANGE_COORD_AT_{idx}"}
        parsed.append((w[0], w[1], w[2], w[3], w[4]))

    n = len(parsed)
    if len(set(parsed)) != n:
        return {"valid": False, "reason": "DUPLICATE_CODEWORDS_DETECTED"}

    checked_pairs = 0
    for i in range(n):
        u = parsed[i]
        for j in range(i + 1, n):
            v = parsed[j]
            checked_pairs += 1
            all_close = True
            for k in range(5):
                diff = (u[k] - v[k]) % 7
                if diff not in (0, 1, 6):
                    all_close = False
                    break
            if all_close:
                return {
                    "valid": False,
                    "reason": f"ADJACENT_CONFLICT_PAIR_{i}_{j}",
                    "word_i": u,
                    "word_j": v,
                }

    meets_threshold = n >= min_required
    return {
        "valid": meets_threshold,
        "independent_verified": True,
        "codeword_count": n,
        "checked_pairs": checked_pairs,
        "min_required": min_required,
        "shannon_lower_bound": round(n ** (1.0 / 5.0), 8) if n > 0 else 0.0,
        "reason": "OK" if meets_threshold else f"SUB_THRESHOLD_{n}_LT_{min_required}",
    }


def exact_ostergard_max_independent_set(adj_masks: Sequence[int], n: int) -> List[int]:
    """Ostergard (2002) geri-sonek siniri ile 100% kesin maksimum bagimsiz kume bulucu."""
    if n == 0:
        return []
    c = [0] * (n + 1)
    best_set: List[int] = []

    def expand(cand_mask: int, chosen: List[int], target: int) -> Optional[List[int]]:
        if len(chosen) == target:
            return list(chosen)
        if cand_mask.bit_count() < (target - len(chosen)):
            return None
        m = cand_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if len(chosen) + c[v] < target:
                return None
            m ^= lsb
            res = expand(m & ~adj_masks[v], chosen + [v], target)
            if res is not None:
                return res
        return None

    full_mask = (1 << n) - 1
    for i in range(n - 1, -1, -1):
        suffix_mask = full_mask ^ ((1 << (i + 1)) - 1)
        cand = suffix_mask & ~adj_masks[i]
        attempt = expand(cand, [i], len(best_set) + 1)
        if attempt is not None:
            best_set = attempt
        c[i] = len(best_set)
    return best_set


def verify_ramsey_r3_10_matrix(
    matrix: Sequence[Sequence[int]],
    expected_n: int = 40,
) -> Dict[str, object]:
    """n=40 R(3,10) komsuluk matrisini ucgensizlik (0 K_3) ve alpha(G) <= 9 icin kesin dogrular."""
    if not isinstance(matrix, list) or len(matrix) != expected_n:
        return {"valid": False, "reason": "BAD_VERTEX_COUNT"}

    n = expected_n
    adj_masks = [0] * n
    edge_count = 0

    for r in range(n):
        row = matrix[r]
        if not isinstance(row, list) or len(row) != n:
            return {"valid": False, "reason": f"BAD_ROW_LEN_AT_{r}"}
        if row[r] != 0:
            return {"valid": False, "reason": f"SELF_LOOP_AT_{r}"}
        for c_idx in range(r + 1, n):
            val_rc = row[c_idx]
            val_cr = matrix[c_idx][r]
            if val_rc not in (0, 1) or isinstance(val_rc, bool) or val_rc != val_cr:
                return {"valid": False, "reason": f"ASYMMETRIC_OR_NONBINARY_{r}_{c_idx}"}
            if val_rc == 1:
                adj_masks[r] |= 1 << c_idx
                adj_masks[c_idx] |= 1 << r
                edge_count += 1

    for i in range(n):
        for j in range(i + 1, n):
            if (adj_masks[i] >> j) & 1:
                common = adj_masks[i] & adj_masks[j]
                if common != 0:
                    k = (common & -common).bit_length() - 1
                    return {
                        "valid": False,
                        "reason": "TRIANGLE_DETECTED",
                        "triangle": [i, j, k],
                    }

    max_indep = exact_ostergard_max_independent_set(adj_masks, n)
    alpha_val = len(max_indep)
    if alpha_val >= 10:
        return {
            "valid": False,
            "reason": "INDEPENDENT_SET_GE_10_DETECTED",
            "alpha": alpha_val,
            "violating_set": max_indep[:10],
        }

    degrees = [m.bit_count() for m in adj_masks]
    return {
        "valid": True,
        "reason": "OK",
        "n": n,
        "edges": edge_count,
        "min_degree": min(degrees),
        "max_degree": max(degrees),
        "triangles": 0,
        "exact_alpha": alpha_val,
    }


def harvest_violated_10_indep_sets_permuted(
    adj: Sequence[int],
    max_sets: int = 256,
    seed: int = 20261208,
) -> List[Tuple[int, ...]]:
    """Permuted-order bitmask DFS harvester for I_10 cuts.

    Fixes the unused-`perm` bug in the original STRAT-7AD06DE374 draft by
    relabeling vertices according to the randomized degree-sorted permutation
    before running LSB bitmask DFS, then mapping discovered sets back.
    """
    n = len(adj)
    rng = random.Random(seed)
    perm = list(range(n))
    rng.shuffle(perm)
    perm.sort(key=lambda v: adj[v].bit_count())
    inv = [0] * n
    for new_i, old_v in enumerate(perm):
        inv[old_v] = new_i

    perm_adj = [0] * n
    for new_u, old_u in enumerate(perm):
        m = adj[old_u]
        pm = 0
        while m:
            lsb = m & -m
            old_v = lsb.bit_length() - 1
            m ^= lsb
            pm |= 1 << inv[old_v]
        perm_adj[new_u] = pm

    found: List[Tuple[int, ...]] = []
    seen: Set[Tuple[int, ...]] = set()
    full_mask = (1 << n) - 1

    def dfs(cand_mask: int, chosen: List[int]) -> None:
        if len(found) >= max_sets:
            return
        if len(chosen) == 10:
            tup = tuple(sorted(perm[idx] for idx in chosen))
            if tup not in seen:
                seen.add(tup)
                found.append(tup)
            return
        need = 10 - len(chosen)
        if cand_mask.bit_count() < need:
            return
        m = cand_mask
        while m and len(found) < max_sets:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            dfs(m & ~perm_adj[v], chosen + [v])

    dfs(full_mask, [])
    return found


def verify_live_v23_bundles(
    shannon_json: pathlib.Path = LIVE_SHANNON_JSON,
    ramsey_json: pathlib.Path = LIVE_RAMSEY_JSON,
) -> Dict[str, object]:
    """Cross-verifies the live STRAT-7AD06DE374 v23 Colab bundles independently."""
    sh_data = json.loads(shannon_json.read_text(encoding="utf-8"))
    rm_data = json.loads(ramsey_json.read_text(encoding="utf-8"))

    sh_best_367 = verify_c7_5_codewords(
        sh_data["witnesses"]["best_overall"]["codewords"], min_required=367
    )
    sh_best_368 = verify_c7_5_codewords(
        sh_data["witnesses"]["best_overall"]["codewords"], min_required=368
    )
    top3_results = [
        verify_c7_5_codewords(item["codewords"], min_required=367)
        for item in sh_data["witnesses"].get("new_non_isomorphic_367_top3", [])
    ]

    adj_masks = rm_data["witnesses"]["best_overall"]["adj_masks"]
    matrix_40 = [[1 if ((adj_masks[r] >> c) & 1) else 0 for c in range(40)] for r in range(40)]
    rm_verdict = verify_ramsey_r3_10_matrix(matrix_40, expected_n=40)

    return {
        "shannon_best_at_367": sh_best_367,
        "shannon_best_at_368": sh_best_368,
        "shannon_top3_all_valid_367": all(r["valid"] for r in top3_results),
        "shannon_top3_count": len(top3_results),
        "ramsey_best_verdict": rm_verdict,
    }


class TestBagimsizDogrulayici(unittest.TestCase):
    def test_01_c7_5_linear_343_positive_and_tamper_negative(self) -> None:
        code_343 = [
            [x, y, z, (2 * x + 3 * y + 2 * z) % 7, (4 * x + y + 6 * z) % 7]
            for x in range(7)
            for y in range(7)
            for z in range(7)
        ]
        res_base = verify_c7_5_codewords(code_343, min_required=343)
        self.assertTrue(res_base["valid"])
        self.assertEqual(res_base["codeword_count"], 343)
        self.assertEqual(res_base["checked_pairs"], 343 * 342 // 2)

        res_rec = verify_c7_5_codewords(code_343, min_required=368)
        self.assertFalse(res_rec["valid"])
        self.assertTrue(res_rec["independent_verified"])

        tampered = code_343 + [[1, 1, 1, 1, 1]]
        res_bad = verify_c7_5_codewords(tampered, min_required=343)
        self.assertFalse(res_bad["valid"])
        self.assertIn("ADJACENT_CONFLICT_PAIR", str(res_bad["reason"]))

    def test_02_ramsey_verifier_rejects_triangle_and_i10(self) -> None:
        empty_40 = [[0] * 40 for _ in range(40)]
        res_i10 = verify_ramsey_r3_10_matrix(empty_40, expected_n=40)
        self.assertFalse(res_i10["valid"])
        self.assertEqual(res_i10["reason"], "INDEPENDENT_SET_GE_10_DETECTED")

        tri_40 = [[0] * 40 for _ in range(40)]
        for a, b in ((0, 1), (1, 2), (0, 2)):
            tri_40[a][b] = 1
            tri_40[b][a] = 1
        res_tri = verify_ramsey_r3_10_matrix(tri_40, expected_n=40)
        self.assertFalse(res_tri["valid"])
        self.assertEqual(res_tri["reason"], "TRIANGLE_DETECTED")

    def test_03_c5_ramsey_r3_3_n5_exact_check(self) -> None:
        c5 = [[0] * 5 for _ in range(5)]
        for i in range(5):
            j = (i + 1) % 5
            c5[i][j] = 1
            c5[j][i] = 1
        res_c5 = verify_ramsey_r3_10_matrix(c5, expected_n=5)
        self.assertTrue(res_c5["valid"])
        self.assertEqual(res_c5["exact_alpha"], 2)


def main() -> int:
    parser = argparse.ArgumentParser(description="Sifir-guven bagimsiz tanik dogrulayici")
    parser.add_argument("--self-test", action="store_true", help="Birim testlerini kos")
    parser.add_argument("--verify-v23", action="store_true", help="Canli v23 paketlerini capraz dogrula")
    parser.add_argument("--c7-json", type=str, help="C_7^5 JSON tanik dosya yolu")
    parser.add_argument("--r310-json", type=str, help="R(3,10) n=40 JSON tanik dosya yolu")
    parser.add_argument("--min-words", type=int, default=368, help="C_7^5 minimum kod sozcugu")
    args = parser.parse_args()

    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestBagimsizDogrulayici)
        runner = unittest.TextTestRunner(verbosity=2)
        return 0 if runner.run(suite).wasSuccessful() else 1

    if args.verify_v23:
        out = verify_live_v23_bundles()
        print(json.dumps(out, indent=2, sort_keys=True))
        ok = (
            out["shannon_best_at_367"]["valid"]
            and (not out["shannon_best_at_368"]["valid"])
            and out["shannon_top3_all_valid_367"]
            and out["ramsey_best_verdict"]["reason"] == "INDEPENDENT_SET_GE_10_DETECTED"
            and out["ramsey_best_verdict"]["alpha"] == 10
        )
        return 0 if ok else 1

    exit_code = 0
    if args.c7_json:
        p = pathlib.Path(args.c7_json)
        raw = p.read_bytes()
        data = json.loads(raw.decode("utf-8"))
        verdict = verify_c7_5_codewords(data["codewords"], min_required=args.min_words)
        verdict["sha256"] = hashlib.sha256(raw).hexdigest()
        print(json.dumps(verdict, indent=2))
        if not verdict["valid"]:
            exit_code = 1

    if args.r310_json:
        p = pathlib.Path(args.r310_json)
        raw = p.read_bytes()
        data = json.loads(raw.decode("utf-8"))
        verdict = verify_ramsey_r3_10_matrix(data["adjacency_matrix"], expected_n=40)
        verdict["sha256"] = hashlib.sha256(raw).hexdigest()
        print(json.dumps(verdict, indent=2))
        if not verdict["valid"]:
            exit_code = 1

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
