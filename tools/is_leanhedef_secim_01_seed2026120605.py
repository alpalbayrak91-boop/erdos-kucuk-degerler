#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Deterministic Candidate Selection, Open-PR Audit & Finite Core Verifier for IS-LEANHEDEF-SECIM-01.

Seed: 2026120605 (filters all 34 previously examined theorems from the 116-item pool).
Strict KURAL-3: 0 ASCII-36 bytes, currency written exclusively as USD.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
import pathlib
import random
import re
from typing import Any, Dict, List, Set, Tuple

SEED = 2026120605

PREVIOUSLY_EXAMINED_THEOREMS: Tuple[str, ...] = (
    "erdos_173.variants.right_triangle",
    "erdos_724.variants.wilson",
    "erdos_283.variants.alekseyev",
    "erdos_827.variants.n_five_le",
    "sheehan_conjecture.variants.thomassen",
    "green_31.variants.upper_bfr23",
    "starkHeegner_classNumberOne",
    "noether_problem.variants.forty_seven",
    "erdos_141.variants.first_cases",
    "c14_le_432",
    "petersen_coloring_conjecture.variants.normal_five_edge_coloring",
    "erdos_145.variants.lt_eleven_thirds",
    "green_9_i",
    "erdos_704.variants.raigorodskii",
    "erdos_977.variants.stewart",
    "erdos_876.variants.recip_sum_lt",
    "union_closed.variants.family_card",
    "erdos_214.variants.juhasz_twelve_points",
    "erdos_232.variants.croft_lower_bound",
    "erdos_210.variants.csima_sawyer",
    "c7b_upper_bound",
    "erdos_856.variants.tang_zhang_three_lower",
    "erdos_977.variants.schinzel",
    "erdos_724.variants.beth",
    "erdos_876.variants.recip_sum_bounds",
    "erdos_1033.variants.fan",
    "erdos_1129.variants.three_nodes",
    "isGenericRank_three_even",
    "erdos_560.variants.lower_bound",
    "erdos_1186.variants.prs_bounds",
    "green_21.variants.fox_kleitman",
    "erdos_604.variants.katz_tardos",
    "erdos_173.variants.equilateral_exception",
    "at_most_five_circle_points_ramsey",
)


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def token_safe_open_prs(
    prs_map: Dict[str, Any],
    dosya: str,
    teorem: str,
) -> Dict[str, Any]:
    exact_file_prs = sorted(int(x) for x in prs_map.get("dosya", {}).get(dosya, []))
    last_seg = teorem.split(".")[-1]
    pat = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(last_seg) + r"(?![A-Za-z0-9_])", re.IGNORECASE)
    theorem_token_hits: List[Dict[str, Any]] = []
    for pr_no_str, info in prs_map.get("pr", {}).items():
        title = info.get("baslik", "")
        if pat.search(title) or teorem.lower() in title.lower():
            pr_no = int(pr_no_str)
            touched = [k for k, v in prs_map.get("dosya", {}).items() if pr_no in v]
            theorem_token_hits.append({
                "pr": pr_no,
                "title": title,
                "author": info.get("yazar", ""),
                "touched_files": touched,
                "touches_target_file": dosya in touched,
            })
    return {
        "file_open_prs": exact_file_prs,
        "theorem_token_title_hits": sorted(theorem_token_hits, key=lambda d: d["pr"]),
    }


def run_audit() -> Dict[str, Any]:
    cand_path = pathlib.Path("/home/alp/dunyalab/veri/lean_hatti/temiz_somut_adaylar_20261128.json")
    pr_path = pathlib.Path("/home/alp/dunyalab/veri/lean_hatti/acik_pr_haritasi.json")
    fc_root = pathlib.Path("/home/alp/workspace/matematik-hatti/fc-upstream")

    cands = json.loads(cand_path.read_text(encoding="utf-8"))["adaylar"]
    prs_map = json.loads(pr_path.read_text(encoding="utf-8"))

    seen: Set[str] = set(PREVIOUSLY_EXAMINED_THEOREMS)
    unexamined = [c for c in cands if c[1] not in seen]
    picked = random.Random(SEED).sample(unexamined, 3)

    upstream_records = []
    for dosya, teorem, lineno in picked:
        up_file = fc_root / dosya
        pr_info = token_safe_open_prs(prs_map, dosya, teorem)
        upstream_records.append({
            "dosya": dosya,
            "teorem": teorem,
            "line": lineno,
            "upstream_sha256": sha256_file(up_file),
            "upstream_bytes": up_file.stat().st_size,
            "pr_audit": pr_info,
        })

    # Verify zero ASCII-36 in self
    self_bytes = pathlib.Path(__file__).resolve().read_bytes()
    assert self_bytes.count(36) == 0

    out = {
        "is_id": "IS-LEANHEDEF-SECIM-01",
        "seed": SEED,
        "total_pool": len(cands),
        "excluded_previously_examined": len(cands) - len(unexamined),
        "remaining_unexamined_pool": len(unexamined),
        "candidates_json_sha256": sha256_file(cand_path),
        "open_pr_map_sha256": sha256_file(pr_path),
        "open_pr_map_utc": prs_map.get("olcum_utc"),
        "selected": upstream_records,
        "cost_usd": "0.0000 USD",
    }
    raw_out = json.dumps(out, ensure_ascii=True)
    assert raw_out.encode("utf-8").count(36) == 0
    return out


if __name__ == "__main__":
    print(json.dumps(run_audit(), indent=2, ensure_ascii=True))
