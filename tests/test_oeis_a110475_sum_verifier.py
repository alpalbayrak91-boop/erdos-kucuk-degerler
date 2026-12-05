import pathlib
import unittest

from tools.oeis_a110475_sum_verifier import (
    EXCEPTIONAL_SET,
    a110475,
    build_spf,
    semiprime_divisor_count,
    verify_range,
)


class TestOeisA110475SumVerifier(unittest.TestCase):
    def test_initial_values_match_oeis(self) -> None:
        spf = build_spf(30)
        expected = [
            0, 0, 0, 1, 0, 1, 0, 1, 1, 1,
            0, 2, 0, 1, 1, 1, 0, 2, 0, 2,
            1, 1, 0, 2, 1,
        ]
        actual = [a110475(n, spf) for n in range(1, 26)]
        self.assertEqual(actual, expected)

    def test_a346041_unique_semiprime_divisor_equivalence(self) -> None:
        spf = build_spf(5000)
        for n in range(1, 5001):
            self.assertEqual(a110475(n, spf) == 1, semiprime_divisor_count(n, spf) == 1)

    def test_exceptional_set_up_to_20000(self) -> None:
        rep = verify_range(limit=20000, count_limit=40)
        self.assertEqual(tuple(rep["exceptional_set"]), EXCEPTIONAL_SET)
        self.assertEqual(rep["a346041_equivalence_mismatches"], 0)
        self.assertEqual(rep["self_test"], "PASS")
        self.assertEqual(
            rep["r_110475_first_40"][:16],
            [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 2, 1, 2],
        )

    def test_opsec_zero_ascii36_in_artifacts(self) -> None:
        root = pathlib.Path(__file__).resolve().parent.parent
        for rel in (
            "formal/OeisA110475SumOfOneSymbolSoundness.lean",
            "tools/oeis_a110475_sum_verifier.py",
            "tests/test_oeis_a110475_sum_verifier.py",
        ):
            p = root / rel
            if p.exists():
                data = p.read_bytes()
                self.assertEqual(data.count(36), 0, f"Found ASCII-36 in {rel}")


if __name__ == "__main__":
    unittest.main()
