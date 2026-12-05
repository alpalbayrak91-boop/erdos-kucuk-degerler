# SPDX-License-Identifier: MIT
"""Pure-Python verifier test for b_2(P_5 x P_5) = 8 witness JSON (STRAT-B0C2C49432)."""
from __future__ import annotations

import hashlib
import json
import pathlib
import unittest

WITNESS_PATH = (
    pathlib.Path(__file__).resolve().parent.parent
    / "results"
    / "b2_p5x5_exact_witness_20261205.json"
)


def _canonical_sha256(payload: object) -> str:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _sim_bitmask(rows: int, cols: int, seeds: list[list[int]]) -> tuple[int | None, int]:
    nv = rows * cols
    adj = [0] * nv
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                nr, nc = r + dr, c + dc
                if 0 <= nr < rows and 0 <= nc < cols:
                    adj[u] |= 1 << (nr * cols + nc)
    full = (1 << nv) - 1
    mask = 0
    t = 0
    idx = 0
    while mask != full and t < 5 * (rows + cols):
        t += 1
        nm = mask
        for v in range(nv):
            if not (mask & (1 << v)) and (mask & adj[v]).bit_count() >= 2:
                nm |= 1 << v
        mask = nm
        if mask == full:
            return t, idx
        while idx < len(seeds):
            r, c = seeds[idx]
            idx += 1
            bit = 1 << (r * cols + c)
            if not (mask & bit):
                mask |= bit
                break
        if mask == full:
            return t, idx
    return (t if mask == full else None), idx


def _sim_2d_array(rows: int, cols: int, seeds: list[list[int]]) -> tuple[int | None, int]:
    burned = [[False] * cols for _ in range(rows)]
    total = rows * cols
    cnt = 0
    t = 0
    idx = 0
    while cnt < total and t < 5 * (rows + cols):
        t += 1
        to_burn = []
        for r in range(rows):
            for c in range(cols):
                if not burned[r][c]:
                    nb = (
                        (r > 0 and burned[r - 1][c])
                        + (r + 1 < rows and burned[r + 1][c])
                        + (c > 0 and burned[r][c - 1])
                        + (c + 1 < cols and burned[r][c + 1])
                    )
                    if nb >= 2:
                        to_burn.append((r, c))
        for r, c in to_burn:
            burned[r][c] = True
            cnt += 1
        if cnt == total:
            return t, idx
        while idx < len(seeds):
            sr, sc = seeds[idx]
            idx += 1
            if not burned[sr][sc]:
                burned[sr][sc] = True
                cnt += 1
                break
        if cnt == total:
            return t, idx
    return (t if cnt == total else None), idx


class TestB2P5x5ExactWitness(unittest.TestCase):
    def test_witness_json_integrity_and_replay(self) -> None:
        self.assertTrue(WITNESS_PATH.is_file(), f"Missing {WITNESS_PATH}")
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["exact_b2_p5x5"], 8)
        self.assertEqual(data["status"], "PROVED")
        self.assertEqual(data["usage"]["modal_consumed_usd"], 0.0)
        self.assertEqual(data["usage"]["alp_bulut_cpu_sec"], 0.0)

        d1 = data["direction_1_sat_b2_le_7"]
        d2 = data["direction_2_cpsat_b2_le_8"]
        self.assertEqual(d1["exit_code"], 0)
        self.assertEqual(d1["status"], "UNSAT")
        self.assertEqual(d1["solution_count"], 0)
        self.assertEqual(d2["exit_code"], 0)
        self.assertEqual(d2["status"], "OPTIMAL")
        self.assertEqual(d2["solution_count"], 1)
        self.assertEqual(d2["seeds_count"], 6)

        seeds = d2["witness_seeds"]
        self.assertEqual(_sim_bitmask(5, 5, seeds), (8, 6))
        self.assertEqual(_sim_2d_array(5, 5, seeds), (8, 6))

        canonical = {
            "graph": "P_5 x P_5",
            "exact_b2": data["exact_b2_p5x5"],
            "t7_sat_status": d1["status"],
            "t7_solution_count": d1["solution_count"],
            "t8_cpsat_status": d2["status"],
            "t8_solution_count": d2["solution_count"],
            "t8_min_seeds_count": d2["seeds_count"],
            "t8_witness_seeds": seeds,
            "t8_sim_bitmask": d2["independent_sim_bitmask"],
            "t8_sim_2d_array": d2["independent_sim_2d_array"],
        }
        self.assertEqual(_canonical_sha256(canonical), data["witness_sha256"])


if __name__ == "__main__":
    unittest.main()
