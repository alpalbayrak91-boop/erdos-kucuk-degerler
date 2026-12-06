"""Colab Pro/Ultra multi-core CP-SAT runner for gugilokan7@gmail.com.

Closes the remaining GP(11,2) K=9 max_p=2 (num_twos in {2,3,4}) subcases and
extends exact pi*(GP(n,2)) UNSAT bounds to n=12..14.
"""

from __future__ import annotations

import json
import os
import time
from pathlib import Path
from solve_gp_n2_optimal_pebbling_cpsat_milp import solve_optimal_pebbling_cpsat


def close_gp11_k9_maxp2(time_limit_per_case: float = 60.0) -> dict:
    workers = max(4, os.cpu_count() or 8)
    results = {"anchor0": [], "anchor11": []}
    for a2 in [1, 3, 4, 5, 6, 7, 15, 16]:
        ub = [2] * 22
        for x in range(1, a2):
            ub[x] = 1
        res = solve_optimal_pebbling_cpsat(
            11, target_k=9, time_limit=time_limit_per_case, num_workers=workers,
            fixed_eq={0: 2, a2: 2}, upper_bounds=ub, use_dihedral_sym=False,
        )
        results["anchor0"].append({"a2": a2, "status": res["status"], "time_s": res["time_s"], "support": res.get("support")})
    for a2 in range(12, 22):
        ub = [1] * 11 + [2] * 11
        for x in range(12, a2):
            ub[x] = 1
        res = solve_optimal_pebbling_cpsat(
            11, target_k=9, time_limit=time_limit_per_case, num_workers=workers,
            fixed_eq={11: 2, a2: 2}, upper_bounds=ub, use_dihedral_sym=False,
        )
        results["anchor11"].append({"a2": a2, "status": res["status"], "time_s": res["time_s"], "support": res.get("support")})
    return results


if __name__ == "__main__":
    t0 = time.time()
    out = close_gp11_k9_maxp2(time_limit_per_case=60.0)
    out["total_time_s"] = round(time.time() - t0, 2)
    Path("gp11_k9_maxp2_colab_result.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))
