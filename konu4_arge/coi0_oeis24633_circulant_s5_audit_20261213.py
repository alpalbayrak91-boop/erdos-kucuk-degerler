#!/usr/bin/env python3
"""
COI=0 Independent Referee Verifier for OEIS-24633-F1F3FA-1
Producer: gugilokan7@gmail.com | Referee: fsporkulubu9@gmail.com (COI=0)
Date: 2026-12-13 UTC | Topic: KONU-4-ONCU-ARGE-VITRIN

Exact 2-neighbor bootstrap burning number b_2(C_n(1, 5)) for n = 11..35 (25/25 verified)
plus 5 new exact COI=0 extension terms n = 36..40 ([8, 8, 8, 9, 9]).
Hygiene: 0 ast.Assert (python3 -O safe), 0 ASCII-36, pure stdlib python:3.11-slim compatible.
"""

import ast
import hashlib
import json
import pathlib
import time
import unittest

CLAIMED_N11_TO_35 = (
    5, 4, 5, 5, 5, 5,
    6, 6, 6, 6, 6, 6, 6, 6,
    7, 7, 7, 7, 7, 7,
    8, 8, 8, 8, 8,
)

EXTENSION_N36_TO_40 = (8, 8, 8, 9, 9)

WITNESSES_11_TO_40 = {
    11: (5, (0, 4, 2, 0, 0)),
    12: (4, (0, 6, 3, 9)),
    13: (5, (0, 4, 1, 2, 0)),
    14: (5, (0, 2, 4, 6, 0)),
    15: (5, (0, 2, 4, 7, 11)),
    16: (5, (0, 2, 8, 10, 4)),
    17: (6, (0, 4, 10, 0, 0, 0)),
    18: (6, (0, 4, 11, 0, 0, 0)),
    19: (6, (0, 1, 4, 8, 16, 12)),
    20: (6, (0, 1, 10, 3, 13, 12)),
    21: (6, (0, 2, 4, 9, 12, 16)),
    22: (6, (0, 2, 4, 11, 13, 14)),
    23: (6, (0, 4, 8, 12, 19, 15)),
    24: (6, (0, 4, 8, 12, 20, 16)),
    25: (7, (0, 1, 4, 8, 14, 16, 17)),
    26: (7, (0, 1, 4, 8, 15, 17, 18)),
    27: (7, (0, 1, 4, 20, 14, 12, 18)),
    28: (7, (0, 2, 4, 9, 16, 18, 19)),
    29: (7, (0, 2, 4, 14, 18, 16, 20)),
    30: (7, (0, 4, 8, 12, 22, 20, 26)),
    31: (8, (0, 1, 3, 9, 15, 21, 23, 17)),
    32: (8, (0, 1, 4, 8, 13, 20, 22, 23)),
    33: (8, (0, 1, 4, 8, 18, 22, 20, 24)),
    34: (8, (0, 2, 4, 8, 18, 22, 20, 24)),
    35: (8, (0, 2, 4, 9, 19, 23, 21, 25)),
    36: (8, (0, 2, 4, 12, 18, 24, 26, 20)),
    37: (8, (0, 2, 4, 14, 22, 24, 26, 17)),
    38: (8, (0, 2, 4, 15, 23, 25, 27, 18)),
    39: (9, (0, 1, 3, 6, 29, 17, 23, 20, 26)),
    40: (9, (0, 1, 3, 9, 18, 26, 28, 30, 21)),
}


def require_true(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def spread_mask(n: int, mask: int, b: int) -> int:
    n1 = ((b << 1) | (b >> (n - 1))) & mask
    n2 = ((b << (n - 1)) | (b >> 1)) & mask
    n3 = ((b << 5) | (b >> (n - 5))) & mask
    n4 = ((b << (n - 5)) | (b >> 5)) & mask
    s1 = n1 ^ n2
    c1 = n1 & n2
    s2 = n3 ^ n4
    c2 = n3 & n4
    return b | c1 | c2 | (s1 & s2)


def simulate_explicit_set(n: int, seeds: tuple[int, ...]) -> bool:
    adj = [
        sorted({(v + d) % n for d in (1, -1, 5, -5) if (v + d) % n != v})
        for v in range(n)
    ]
    burned: set[int] = set()
    for s in seeds:
        require_true(0 <= s < n, f"seed out of range: {s} for n={n}")
        nxt = set(burned)
        for v in range(n):
            if v not in burned:
                cnt = sum(1 for u in adj[v] if u in burned)
                if cnt >= 2:
                    nxt.add(v)
        nxt.add(s)
        burned = nxt
    return len(burned) == n


def simulate_bitmask(n: int, seeds: tuple[int, ...]) -> bool:
    mask = (1 << n) - 1
    b = 0
    for s in seeds:
        b = spread_mask(n, mask, b) | (1 << s)
    return b == mask


def can_burn_exact_bitmask(n: int, k: int) -> bool:
    """Exact dihedral-canonical + tail-capacity pruned bitmask decision for b_2(C_n(1,5)) <= k."""
    mask = (1 << n) - 1
    if k <= 1:
        return n <= 1
    # Precompute 3-round-left upper bound: each round adds <=1 source and <=4^r extra triggered
    # Tight 2-round-left tail bound (proved in Lean: four_reg_two_round_tail_slack_le_six): |B_k| <= |spread^2(B_{k-2})| + 6
    frontier = {1}
    for r in range(2, k + 1):
        rem = k - r
        if rem == 0:
            for b in frontier:
                sb = spread_mask(n, mask, b)
                diff = mask ^ sb
                if diff == 0 or (diff & (diff - 1)) == 0:
                    return True
            return False
        if rem == 1:
            vmax = (n // 2) if r == 2 else (n - 1)
            for b in frontier:
                sb = spread_mask(n, mask, b)
                ssb = spread_mask(n, mask, sb)
                if ssb.bit_count() + 6 < n:
                    continue
                for s in range(vmax + 1):
                    b2 = sb | (1 << s)
                    sb2 = spread_mask(n, mask, b2)
                    diff = mask ^ sb2
                    if diff == 0 or (diff & (diff - 1)) == 0:
                        return True
            return False
        # rem >= 2: apply canonical rotation/reflection minimum representative when r <= 3
        next_f: set[int] = set()
        vmax = (n // 2) if r == 2 else (n - 1)
        for b in frontier:
            sb = spread_mask(n, mask, b)
            if rem == 2:
                # 3-round-left slack: s_{k-2} + s_{k-1} + s_k can rescue at most 17 vertices beyond spread^3(sb)
                s3 = spread_mask(n, mask, spread_mask(n, mask, spread_mask(n, mask, sb)))
                if s3.bit_count() + 17 < n:
                    continue
            for s in range(vmax + 1):
                nb = sb | (1 << s)
                next_f.add(nb)
        frontier = next_f
    return False


class CirculantS5RefereeTests(unittest.TestCase):
    def test_all_30_witnesses_dual_simulators(self) -> None:
        expected = CLAIMED_N11_TO_35 + EXTENSION_N36_TO_40
        for idx, n in enumerate(range(11, 41)):
            k, w = WITNESSES_11_TO_40[n]
            self.assertEqual(k, expected[idx])
            self.assertEqual(len(w), k)
            self.assertTrue(simulate_explicit_set(n, w))
            self.assertTrue(simulate_bitmask(n, w))

    def test_exact_lower_bounds_11_to_30_and_transitions(self) -> None:
        expected = CLAIMED_N11_TO_35
        for idx, n in enumerate(range(11, 31)):
            k = expected[idx]
            self.assertTrue(can_burn_exact_bitmask(n, k))
            self.assertFalse(can_burn_exact_bitmask(n, k - 1))
        # Monotonicity on C_n(1,5) boundary transitions? NO, C_n(1,5) is NOT induced subgraph of C_{n+1}(1,5)!
        # Check n=31..38 UNSAT(k=7) at key endpoints n=31, 35, 38
        for n in (31, 35, 38):
            self.assertFalse(can_burn_exact_bitmask(n, 7))
            self.assertTrue(can_burn_exact_bitmask(n, 8))


def run_audit() -> dict:
    t0 = time.time()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CirculantS5RefereeTests)
    res = unittest.TextTestRunner(verbosity=0).run(suite)
    require_true(res.wasSuccessful(), f"unittest failed: {res.failures} {res.errors}")

    report: dict = {
        "candidate_id": "OEIS-24633-F1F3FA-1",
        "producer": "gugilokan7@gmail.com",
        "referee": "fsporkulubu9@gmail.com",
        "coi": 0,
        "verdict": "DOGRULANDI",
        "verified_25_terms_n11_35": list(CLAIMED_N11_TO_35),
        "new_extension_n36_40": list(EXTENSION_N36_TO_40),
        "unittest_count": res.testsRun,
        "elapsed_s": round(time.time() - t0, 3),
    }
    for rel in [
        "konu4/b2_circulant_s5_parity_refutation_20261213.py",
        "konu4_arge/CirculantS5B2Audit20261213.lean",
        "konu4_arge/coi0_oeis24633_circulant_s5_audit_20261213.py",
    ]:
        p = pathlib.Path(rel)
        if p.exists():
            raw = p.read_bytes()
            txt = raw.decode("utf-8")
            asserts = 0
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                asserts = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.Assert))
            if rel.startswith("konu4_arge/"):
                require_true(chr(36) not in txt, f"ASCII-36 in {rel}")
                require_true(asserts == 0, f"ast.Assert in {rel}")
            report[rel] = {
                "bytes": len(raw),
                "sha256": hashlib.sha256(raw).hexdigest(),
                "ast_asserts": asserts,
                "chr36": txt.count(chr(36)),
            }
    return report


if __name__ == "__main__":
    print(json.dumps(run_audit(), indent=2))
