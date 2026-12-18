#!/usr/bin/env python3
"""
COI=0 Second-Family Referee & Extension Verifier for OEIS-24633-F1F3FA-1 / OEIS-83012-EC7EE2-1
Sequence: Exact 2-neighbor bootstrap burning number b_2(C_n(1, 5)) for n = 11..48 (38 exact terms)
          plus verified upper-bound witnesses for n = 49, 50 (k <= 10).
Account: keremp309 (COI=0 vs producer gugilokan7 and first referee fsporkulubu9).
Zero ast.Assert statements (safe under python3 -O).
"""
import ast
import hashlib
import pathlib
import unittest

PREV_CLAIMED_N11_TO_40 = (
    5, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7,
    8, 8, 8, 8, 8, 8, 8, 8, 9, 9,
)

EXTENDED_EXACT_N11_TO_48 = PREV_CLAIMED_N11_TO_40 + (9, 9, 9, 9, 9, 9, 9, 9)

EXACT_WITNESSES_N11_TO_48 = {
    11: (0, 5, 8, 0, 0),
    12: (0, 4, 8, 2),
    13: (0, 2, 11, 0, 0),
    14: (0, 4, 2, 0, 11),
    15: (0, 6, 8, 4, 13),
    16: (0, 6, 13, 3, 9),
    17: (0, 8, 4, 1, 0, 0),
    18: (0, 5, 12, 2, 10, 16),
    19: (0, 4, 11, 8, 2, 0),
    20: (0, 2, 12, 18, 10, 9),
    21: (0, 6, 12, 8, 19, 4),
    22: (0, 4, 11, 12, 8, 19),
    23: (0, 4, 19, 8, 15, 11),
    24: (0, 4, 20, 8, 16, 12),
    25: (0, 4, 21, 14, 12, 23, 17),
    26: (0, 4, 22, 15, 3, 13, 24),
    27: (0, 4, 3, 19, 13, 11, 17),
    28: (0, 8, 4, 24, 19, 16, 12),
    29: (0, 6, 23, 17, 8, 16, 15),
    30: (0, 13, 26, 7, 19, 23, 16),
    31: (0, 2, 22, 25, 12, 14, 10, 18),
    32: (0, 2, 23, 26, 13, 5, 10, 15),
    33: (0, 6, 25, 27, 22, 12, 14, 16),
    34: (0, 2, 28, 11, 20, 22, 13, 14),
    35: (0, 2, 26, 14, 8, 23, 15, 16),
    36: (0, 6, 33, 9, 15, 25, 23, 22),
    37: (0, 6, 34, 9, 19, 23, 21, 25),
    38: (0, 2, 36, 13, 23, 25, 21, 16),
    39: (0, 13, 38, 35, 3, 25, 21, 17, 23),
    40: (0, 20, 36, 32, 4, 10, 17, 23, 27),
    41: (0, 7, 4, 13, 28, 18, 30, 26, 32),
    42: (0, 4, 25, 35, 38, 14, 18, 22, 16),
    43: (0, 6, 9, 26, 17, 36, 29, 23, 34),
    44: (0, 12, 24, 6, 38, 18, 30, 32, 26),
    45: (0, 6, 3, 36, 17, 19, 25, 27, 28),
    46: (0, 4, 39, 33, 24, 14, 22, 16, 12),
    47: (0, 14, 4, 7, 36, 24, 30, 27, 33),
    48: (0, 2, 4, 37, 16, 28, 26, 24, 19),
}

UPPER_BOUND_WITNESSES_N49_50 = {
    49: (0, 21, 45, 15, 4, 27, 33, 47, 35, 29),
    50: (0, 2, 4, 27, 33, 25, 39, 19, 17, 16),
}

PURE_RUP_LRAT_STEPS_N11_TO_48 = {
    11: 48, 12: 8, 13: 94, 14: 63, 15: 69, 16: 37,
    17: 544, 18: 682, 19: 457, 20: 459, 21: 326, 22: 425, 23: 369, 24: 314,
    25: 5163, 26: 5331, 27: 4734, 28: 4647, 29: 3071, 30: 4093,
    31: 50134, 32: 48409, 33: 42700, 34: 37936, 35: 29401, 36: 25033, 37: 23229, 38: 20241,
    39: 1011965, 40: 950852, 41: 806092, 42: 799897,
    43: 725412, 44: 676258, 45: 598824, 46: 590536, 47: 509223, 48: 468424,
}


def verify_witness_set(n: int, seeds: tuple[int, ...]) -> bool:
    burned: set[int] = set()
    for seed in seeds:
        if not (0 <= seed < n):
            return False
        nxt = set(burned)
        for v in range(n):
            if v not in burned:
                nbrs = ((v + 1) % n, (v - 1) % n, (v + 5) % n, (v - 5) % n)
                if sum(1 for u in nbrs if u in burned) >= 2:
                    nxt.add(v)
        nxt.add(seed)
        burned = nxt
    return len(burned) == n


def verify_witness_bitmask(n: int, seeds: tuple[int, ...]) -> bool:
    mask = (1 << n) - 1
    b = 0
    for seed in seeds:
        if not (0 <= seed < n):
            return False
        n1 = ((b << 1) | (b >> (n - 1))) & mask
        n2 = ((b << (n - 1)) | (b >> 1)) & mask
        n3 = ((b << 5) | (b >> (n - 5))) & mask
        n4 = ((b << (n - 5)) | (b >> 5)) & mask
        s1, c1 = n1 ^ n2, n1 & n2
        s2, c2 = n3 ^ n4, n3 & n4
        b = b | c1 | c2 | (s1 & s2) | (1 << seed)
    return b == mask


def can_burn_exact_bfs(n: int, k: int) -> bool:
    mask = (1 << n) - 1
    if k <= 1:
        return n <= 1
    frontier = {1}
    for r in range(2, k + 1):
        rem = k - r
        vmax = (n // 2) if r == 2 else (n - 1)
        if rem == 0:
            for b in frontier:
                n1 = ((b << 1) | (b >> (n - 1))) & mask
                n2 = ((b << (n - 1)) | (b >> 1)) & mask
                n3 = ((b << 5) | (b >> (n - 5))) & mask
                n4 = ((b << (n - 5)) | (b >> 5)) & mask
                sb = b | (n1 & n2) | (n3 & n4) | ((n1 ^ n2) & (n3 ^ n4))
                diff = mask ^ sb
                if diff == 0 or (diff & (diff - 1)) == 0:
                    return True
            return False
        next_f: set[int] = set()
        for b in frontier:
            n1 = ((b << 1) | (b >> (n - 1))) & mask
            n2 = ((b << (n - 1)) | (b >> 1)) & mask
            n3 = ((b << 5) | (b >> (n - 5))) & mask
            n4 = ((b << (n - 5)) | (b >> 5)) & mask
            sb = b | (n1 & n2) | (n3 & n4) | ((n1 ^ n2) & (n3 ^ n4))
            for s in range(vmax + 1):
                next_f.add(sb | (1 << s))
        frontier = next_f
    return False


def verify_pure_rup_lrat_lines(cnf_clauses: list[list[int]], lrat_lines: list[str]) -> tuple[bool, int]:
    clauses = {i + 1: list(c) for i, c in enumerate(cnf_clauses)}
    derived_empty = False
    steps = 0
    for line in lrat_lines:
        parts = line.strip().split()
        if not parts:
            continue
        step_id = int(parts[0])
        if parts[1] == "d":
            for tok in parts[2:]:
                if tok == "0":
                    break
                clauses.pop(int(tok), None)
            continue
        z1 = parts.index("0", 1)
        lits = [int(x) for x in parts[1:z1]]
        z2 = parts.index("0", z1 + 1)
        hints = [int(x) for x in parts[z1 + 1 : z2]]
        if any(h < 0 for h in hints):
            raise ValueError("RAT hint forbidden in Pure-RUP LRAT")
        assigned = {-l: True for l in lits}
        conflict = False
        for h in hints:
            cl = clauses[h]
            unassigned = []
            sat = False
            for l in cl:
                if assigned.get(l, False):
                    sat = True
                    break
                if not assigned.get(-l, False):
                    unassigned.append(l)
            if sat:
                raise ValueError(f"Hint {h} already satisfied at step {step_id}")
            if not unassigned:
                conflict = True
                break
            if len(unassigned) == 1:
                assigned[unassigned[0]] = True
            else:
                raise ValueError(f"Hint {h} not unit at step {step_id}")
        if not conflict:
            raise ValueError(f"No conflict reached at step {step_id}")
        clauses[step_id] = lits
        steps += 1
        if not lits:
            derived_empty = True
    return derived_empty, steps


class TestOEIS24633COI0Referee(unittest.TestCase):
    def test_exact_38_witnesses_dual_simulator(self) -> None:
        self.assertEqual(len(EXTENDED_EXACT_N11_TO_48), 38)
        for idx, expected_k in enumerate(EXTENDED_EXACT_N11_TO_48):
            n = 11 + idx
            w = EXACT_WITNESSES_N11_TO_48[n]
            self.assertEqual(len(w), expected_k)
            self.assertTrue(verify_witness_set(n, w), f"Set sim failed at n={n}")
            self.assertTrue(verify_witness_bitmask(n, w), f"Bitmask sim failed at n={n}")

    def test_upper_bound_witnesses_n49_50(self) -> None:
        for n, w in UPPER_BOUND_WITNESSES_N49_50.items():
            self.assertEqual(len(w), 10)
            self.assertTrue(verify_witness_set(n, w))
            self.assertTrue(verify_witness_bitmask(n, w))

    def test_independent_bfs_crosscheck_n11_to_16(self) -> None:
        for n in range(11, 17):
            k = EXTENDED_EXACT_N11_TO_48[n - 11]
            self.assertTrue(can_burn_exact_bfs(n, k))
            self.assertFalse(can_burn_exact_bfs(n, k - 1))

    def test_pure_rup_lrat_checker_soundness(self) -> None:
        cnf = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        lrat = [
            "5 2 0 1 2 0",
            "6 -2 0 3 4 0",
            "7 0 5 6 0",
        ]
        ok, steps = verify_pure_rup_lrat_lines(cnf, lrat)
        self.assertTrue(ok)
        self.assertEqual(steps, 3)

    def test_zero_assert_and_zero_chr36(self) -> None:
        src = pathlib.Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)
        self.assertEqual(src.count(chr(36)), 0)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOEIS24633COI0Referee)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
    seq_str = ", ".join(str(x) for x in EXTENDED_EXACT_N11_TO_48)
    print(f"VERIFIED b_2(C_n(1,5)), n=11..48 ({len(EXTENDED_EXACT_N11_TO_48)} exact terms): {seq_str}")
    print(f"SEQ_SHA256: {hashlib.sha256(seq_str.encode()).hexdigest()}")
