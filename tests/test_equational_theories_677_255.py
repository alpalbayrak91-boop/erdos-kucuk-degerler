import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "formal" / "EquationalTheories677Not255.lean"


def step_pair(p):
    a, b = p
    if a == 0:
        return (b + 1, 0)
    return (a - 1, b + 1)


def enum_pair(n):
    p = (0, 0)
    for _ in range(n):
        p = step_pair(p)
    return p


def adjoin(R, bound, a, b):
    if any(x == a and y == b for x, y, _ in R):
        return R, bound
    c = max(bound, a, b) + 1
    new_triples = set(R)
    new_triples.add((a, b, c))
    # sP1: (X, c, a) whenever exists w with (X, a, w) in R and (w, X, b) in R
    for x, y, w in R:
        if y == a and (w, x, b) in R:
            new_triples.add((x, c, a))
    return new_triples, c + 1


def check_invariants(R, bound):
    table = {}
    for x, y, z in R:
        assert 0 <= x < bound and 0 <= y < bound and 0 <= z < bound
        # rule_0: functionality
        if (x, y) in table:
            assert table[(x, y)] == z
        table[(x, y)] = z
    # rule_1: R x0 x1 x2 & R x1 x3 x4 & R x2 x0 x3 -> R x0 x4 x1
    for (x0, x1), x2 in table.items():
        if (x2, x0) in table:
            x3 = table[(x2, x0)]
            if (x1, x3) in table:
                x4 = table[(x1, x3)]
                assert (x0, x4, x1) in R
    # rule_2: R x0 x1 x0 & R x1 x0 x0 -> R x0 x0 x1
    for (x0, x1), z in table.items():
        if z == x0 and table.get((x1, x0)) == x0:
            assert (x0, x0, x1) in R
    # rule_3: R x0 x0 x1 & R x0 x1 x2 & R x2 x0 x0 -> x2 = x0
    for (x0, y), x1 in table.items():
        if y == x0 and (x0, x1) in table:
            x2 = table[(x0, x1)]
            if table.get((x2, x0)) == x0:
                assert x2 == x0
    # rule_4: R x0 x1 x2 & R x1 x3 x0 & R x2 x1 x3 -> R x2 x3 x1
    for (x0, x1), x2 in table.items():
        if (x2, x1) in table:
            x3 = table[(x2, x1)]
            if table.get((x1, x3)) == x0:
                assert (x2, x3, x1) in R


class TestEquationalTheories677Not255(unittest.TestCase):
    def test_lean_file_exists_clean_and_zero_dollar(self):
        self.assertTrue(LEAN_FILE.exists(), f"Missing {LEAN_FILE}")
        text = LEAN_FILE.read_text(encoding="utf-8")
        self.assertEqual(text.count(chr(36)), 0)
        self.assertIn("theorem Equation677_not_implies_Equation255", text)
        # Strip block and line comments before checking forbidden tokens
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        code_lines = [line.split("--")[0] for line in no_block.splitlines()]
        code_only = "\n".join(code_lines)
        for tok in ("sorry", "admit", "native_decide", "unsafe", "axiom "):
            self.assertNotIn(tok, code_only)

    def test_enum_pair_bijection_first_66(self):
        seen = [enum_pair(n) for n in range(66)]
        self.assertEqual(len(set(seen)), 66)
        for a in range(6):
            for b in range(6):
                self.assertIn((a, b), seen)

    def test_greedy_completion_preserves_invariants_and_breaks_eq255(self):
        R = {(1, 1, 2), (2, 1, 2)}
        bound = 3
        check_invariants(R, bound)
        for n in range(30):
            a, b = enum_pair(n)
            R, bound = adjoin(R, bound, a, b)
            check_invariants(R, bound)
        table = {(x, y): z for x, y, z in R}
        self.assertEqual(table[(1, 1)], 2)
        self.assertEqual(table[(2, 1)], 2)
        lhs = table[(table[(table[(1, 1)], 1)], 1)]
        self.assertEqual(lhs, 2)
        self.assertNotEqual(lhs, 1)


if __name__ == "__main__":
    unittest.main()
