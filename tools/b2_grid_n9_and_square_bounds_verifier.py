#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent dual-simulator, perimeter-invariant, and Kissat+DRAT/CaDiCaL
verifier for the 2-burning number b_2(P_m x P_n) on the new column n = 9
(m = 1..9) and extended square diagonal n = 9..12, continuing BLG-FD9E1D97
(Jacobs-Messinger-Trenk, arXiv:2411.02050v2 / DOI 10.61091/ars161-16).

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye,
        ORCID 0009-0008-9737-4477)
Date: 2026-12-08
"""
from __future__ import annotations

import json
from typing import Dict, List, Optional, Tuple

from b2_grid_n8_and_perimeter_verifier import (
    sim_2d_with_perimeter,
    sim_bitmask,
    verify_unsat_dual_solver,
)

Seed = Optional[Tuple[int, int]]

N9_AND_SQUARE_WITNESSES: Dict[str, Dict[str, object]] = {
    "P_1xP_9": {
        "rows": 1,
        "cols": 9,
        "upper_bound": 6,
        "exact": True,
        "seeds": [(0, 3), (0, 1), (0, 5), (0, 8), (0, 7), (0, 0)],
    },
    "P_2xP_9": {
        "rows": 2,
        "cols": 9,
        "upper_bound": 7,
        "exact": True,
        "seeds": [(0, 2), (1, 0), (1, 3), (0, 5), (0, 7), (1, 8), (1, 6)],
    },
    "P_3xP_9": {
        "rows": 3,
        "cols": 9,
        "upper_bound": 8,
        "exact": False,
        "seeds": [(0, 4), (1, 3), (2, 2), (1, 6), (1, 0), (0, 8), (1, 7), (2, 8)],
    },
    "P_4xP_9": {
        "rows": 4,
        "cols": 9,
        "upper_bound": 9,
        "exact": False,
        "seeds": [(0, 4), (2, 6), (2, 4), (3, 3), (2, 1), (1, 8), (0, 0), (3, 0), (3, 8)],
    },
    "P_5xP_9": {
        "rows": 5,
        "cols": 9,
        "upper_bound": 10,
        "exact": False,
        "seeds": [(1, 2), (2, 5), (0, 3), (3, 4), (4, 6), (1, 0), (2, 8), (4, 8), (0, 8), (4, 0)],
    },
    "P_6xP_9": {
        "rows": 6,
        "cols": 9,
        "upper_bound": 11,
        "exact": False,
        "seeds": [(5, 2), (3, 3), (4, 4), (2, 5), (1, 6), (2, 8), (3, 0), (0, 5), (4, 2), (0, 0), (4, 2)],
    },
    "P_7xP_9": {
        "rows": 7,
        "cols": 9,
        "upper_bound": 12,
        "exact": False,
        "seeds": [(4, 4), (4, 2), (3, 5), (1, 4), (6, 4), (3, 7), (3, 0), (3, 8), (6, 4), (0, 5), (0, 1), (0, 8)],
    },
    "P_8xP_9": {
        "rows": 8,
        "cols": 9,
        "upper_bound": 13,
        "exact": False,
        "seeds": [(4, 6), (4, 4), (2, 6), (5, 3), (0, 6), (3, 0), (3, 2), (2, 8), (7, 2), (7, 8), (6, 7), (3, 2), (7, 5)],
    },
    "P_9xP_9": {
        "rows": 9,
        "cols": 9,
        "upper_bound": 13,
        "exact": False,
        "seeds": [(3, 4), (5, 6), (4, 5), (2, 3), (1, 2), (5, 8), (7, 6), (3, 0), (0, 4), (8, 6), (7, 1), (8, 0), (8, 2)],
    },
    "P_10xP_10": {
        "rows": 10,
        "cols": 10,
        "upper_bound": 15,
        "exact": False,
        "seeds": [(5, 3), (6, 4), (7, 5), (3, 3), (2, 2), (0, 4), (4, 7), (5, 0), (9, 5), (5, 9), (9, 1), (9, 9), (1, 9), (0, 9), (9, 0)],
    },
    "P_11xP_11": {
        "rows": 11,
        "cols": 11,
        "upper_bound": 16,
        "exact": False,
        "seeds": [(3, 6), (4, 4), (5, 5), (2, 3), (3, 8), (7, 5), (4, 1), (9, 5), (5, 10), (0, 4), (2, 0), (10, 6), (0, 9), (8, 0), (10, 0), (8, 7)],
    },
    "P_12xP_12": {
        "rows": 12,
        "cols": 12,
        "upper_bound": 18,
        "exact": False,
        "seeds": [(4, 9), (5, 4), (2, 7), (4, 7), (6, 5), (7, 6), (9, 4), (3, 11), (7, 2), (0, 8), (11, 5), (9, 8), (9, 0), (4, 0), (11, 11), (1, 0), (0, 1), (1, 4)],
    },
}


def run_all_checks() -> Dict[str, object]:
    witness_report: Dict[str, object] = {}
    for key, rec in N9_AND_SQUARE_WITNESSES.items():
        r, c, ub = int(rec["rows"]), int(rec["cols"]), int(rec["upper_bound"])
        seeds: List[Seed] = rec["seeds"]  # type: ignore[assignment]
        t_2d, perims = sim_2d_with_perimeter(r, c, seeds)
        t_bm = sim_bitmask(r, c, seeds)
        if t_2d != ub or t_bm != ub:
            raise ValueError(f"Mismatch for {key}: 2d={t_2d}, bm={t_bm}, expected={ub}")
        witness_report[key] = {
            "upper_bound": ub,
            "exact": bool(rec["exact"]),
            "perimeter_lb": (r + c + 1) // 2,
            "final_perimeter": perims[-1],
            "dual_sim_verified": True,
        }
    unsat_certs = [
        verify_unsat_dual_solver(1, 9, 5),
        verify_unsat_dual_solver(2, 9, 6),
    ]
    for cert in unsat_certs:
        if not (cert["kissat_unsat"] and cert["drat_trim_verified"] and cert["cadical_unsat"]):
            raise RuntimeError(f"UNSAT verification failed: {cert}")
    return {"witnesses": witness_report, "unsat_certificates": unsat_certs}


if __name__ == "__main__":
    print(json.dumps(run_all_checks(), indent=2))
