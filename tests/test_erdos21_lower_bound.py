import itertools
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "formal" / "Erdos21LowerBound.lean"


def is_erdos_lovasz_family(n: int, family: list[frozenset[int]]) -> bool:
    if any(len(a) != n for a in family):
        return False
    for a in family:
        for b in family:
            if not (a & b):
                return False
    universe = set().union(*family) if family else set()
    for k in range(n):
        for s in itertools.combinations(universe, k):
            s_set = set(s)
            if not any(s_set.isdisjoint(a) for a in family):
                return False
    return True


def peeling_cover(r: int, family: list[frozenset[int]]) -> set[int]:
    rem = list(family)
    cover: set[int] = set()
    # Phase 1: peel vertices of degree >= 4
    while rem:
        counts: dict[int, int] = {}
        for edge in rem:
            for v in edge:
                counts[v] = counts.get(v, 0) + 1
        v_max, d_max = max(counts.items(), key=lambda kv: kv[1])
        if d_max < 4:
            break
        cover.add(v_max)
        rem = [edge for edge in rem if v_max not in edge]
    # Phase 2: peel vertices of degree >= 3 while |rem| >= r + 2
    while len(rem) >= r + 2:
        counts = {}
        for edge in rem:
            for v in edge:
                counts[v] = counts.get(v, 0) + 1
        v_max, d_max = max(counts.items(), key=lambda kv: kv[1])
        assert d_max >= 3
        cover.add(v_max)
        rem = [edge for edge in rem if v_max not in edge]
    # Phase 3: pair remaining edges
    idx = 0
    while idx + 1 < len(rem):
        common = next(iter(rem[idx] & rem[idx + 1]))
        cover.add(common)
        idx += 2
    if idx < len(rem):
        cover.add(next(iter(rem[idx])))
    return cover


class TestErdos21LowerBound(unittest.TestCase):
    def test_lean_file_signatures_and_hygiene(self) -> None:
        text = LEAN_FILE.read_text(encoding="utf-8")
        self.assertIn("namespace Erdos21", text)
        self.assertIn("def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=", text)
        self.assertIn("noncomputable def f (n : ℕ) : ℕ :=", text)
        self.assertIn(
            "theorem erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by",
            text,
        )
        # Strip leading docstring before checking forbidden proof tokens
        body = text.split("-/", 1)[1]
        for forbidden in ("sorry", "admit", "native_decide", "axiom ", "#eval", "#print"):
            self.assertNotIn(forbidden, body)
        self.assertEqual(text.count(chr(36)), 0)

    def test_powerset_witness_and_peeling_bound(self) -> None:
        for n in range(1, 5):
            family = [
                frozenset(comb)
                for comb in itertools.combinations(range(2 * n - 1), n)
            ]
            self.assertTrue(is_erdos_lovasz_family(n, family))
            cover = peeling_cover(n, family)
            self.assertTrue(all(not cover.isdisjoint(a) for a in family))
            self.assertLessEqual(12 * len(cover), 3 * len(family) + 4 * n + 9)
            self.assertGreaterEqual(len(cover), n)
            self.assertLessEqual(8 * n, 3 * len(family) + 9)

    def test_known_small_values_satisfy_bound(self) -> None:
        known = {1: 1, 2: 3, 3: 6, 4: 9, 5: 13}
        for n, fn in known.items():
            self.assertLessEqual(8 * n, 3 * fn + 9)


if __name__ == "__main__":
    unittest.main()
