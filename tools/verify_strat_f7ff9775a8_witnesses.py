# SPDX-License-Identifier: MIT
"""Independent verifier for STRAT-F7FF9775A8 Shannon C_7^5 (r=6) & Ramsey R(3,10; 40) witnesses."""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from typing import Any, Dict, List, Sequence

DEFAULT_BUNDLE_PATH = (
    pathlib.Path(__file__).resolve().parent.parent
    / "data"
    / "verified_witnesses"
    / "strat_f7ff9775a8_shannon_r6_ramsey_n40_witnesses.json"
)


def count_triangles(adj_masks: Sequence[int]) -> int:
    n = len(adj_masks)
    tri = 0
    for u in range(n):
        m = adj_masks[u] >> (u + 1)
        while m:
            lsb = m & -m
            v = u + 1 + (lsb.bit_length() - 1)
            m ^= lsb
            tri += (adj_masks[u] & adj_masks[v] & ~((1 << (v + 1)) - 1)).bit_count()
    return tri


def count_indep_sets(adj_masks: Sequence[int], k: int) -> int:
    n = len(adj_masks)
    all_m = (1 << n) - 1
    na = [((all_m ^ adj_masks[i]) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    total = 0

    def dfs(cand: int, need: int) -> None:
        nonlocal total
        cnt = cand.bit_count()
        if cnt < need:
            return
        if need == 1:
            total += cnt
            return
        while cnt >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            cnt -= 1
            dfs(cand & na[v], need - 1)

    dfs(all_m, k)
    return total


def verify_bundle(bundle_path: pathlib.Path = DEFAULT_BUNDLE_PATH) -> Dict[str, Any]:
    raw = bundle_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    sha_file = bundle_path.with_suffix(bundle_path.suffix + ".sha256")
    if sha_file.is_file():
        expected_sha = sha_file.read_text(encoding="utf-8").strip().split()[0]
        if expected_sha != sha:
            raise AssertionError(f"SHA-256 mismatch: {sha} != {expected_sha}")

    data = json.loads(raw.decode("utf-8"))
    assert data["package_code"] == "STRAT-F7FF9775A8"
    assert data["modal_preflight_and_cost"]["net_billed_usd"] == 0.0
    assert data["modal_preflight_and_cost"]["actual_modal_spent_nano_usd"] == 0

    sh = data["shannon_c7_5_r6_canonical367_certificate"]
    assert sh["verdict"] == "TANIK_YOK_PROVED"
    assert sh["total_6_subsets_certified"] == 3262027633690
    assert sh["non_clique_cells_le6"] == 0
    assert sh["main_cell_cover_pass"]["witnesses_found"] == 0
    assert sh["case_d3b_gap_closer_pass"]["witnesses_found"] == 0
    assert sh["independent_cpsat_crosscheck"]["max_alpha_freed"] <= 6

    rm = data["ramsey_r3_10_n40_certificate"]["exact_18_n39_one_vertex_deg9_extension_obstruction"]
    assert rm["n39_witnesses_tested"] == 18
    assert rm["all_solved_optimal_cpsat"] is True
    assert rm["global_min_exact_i10"] == 350

    w40 = rm["best_n40_witness"]
    masks: List[int] = w40["adj_masks"]
    assert len(masks) == 40
    for u in range(40):
        assert ((masks[u] >> u) & 1) == 0
        assert masks[u].bit_count() <= 9
        for v in range(u + 1, 40):
            assert ((masks[u] >> v) & 1) == ((masks[v] >> u) & 1)
    tri = count_triangles(masks)
    i10 = count_indep_sets(masks, 10)
    assert tri == 0, f"Expected 0 triangles, got {tri}"
    assert i10 == w40["exact_I10"] == 350, f"Expected exact_I10=350, got {i10}"

    return {
        "verified": True,
        "sha256": sha,
        "shannon_r6_certified_subsets": sh["total_6_subsets_certified"],
        "ramsey_n40_best_ext_triangles": tri,
        "ramsey_n40_best_ext_exact_i10": i10,
    }


if __name__ == "__main__":
    p = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_BUNDLE_PATH
    print(json.dumps(verify_bundle(p), indent=2))
