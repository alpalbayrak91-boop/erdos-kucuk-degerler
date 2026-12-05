"""Machine verifier for teorth/equational_theories Order-5 Table 3 open dual pairs."""

from __future__ import annotations
import itertools
import unittest


def _m(t: tuple[int, ...], n: int, a: int, b: int) -> int:
    return t[a * n + b]


def _op(t: tuple[int, ...], n: int) -> tuple[int, ...]:
    return tuple(t[b * n + a] for a in range(n) for b in range(n))


PRIMARY_EQS = {
    "E17260": lambda t, n, x, y, z: _m(t, n, _m(t, n, y, x), _m(t, n, z, _m(t, n, x, _m(t, n, z, z)))),
    "E17286": lambda t, n, x, y, z: _m(t, n, _m(t, n, y, x), _m(t, n, z, _m(t, n, z, _m(t, n, x, z)))),
    "E20911": lambda t, n, x, y, z: _m(t, n, _m(t, n, y, y), _m(t, n, _m(t, n, _m(t, n, z, x), x), z)),
    "E22446": lambda t, n, x, y, z: _m(t, n, _m(t, n, y, _m(t, n, x, x)), _m(t, n, _m(t, n, x, z), z)),
    "E23337": lambda t, n, x, y, z: _m(t, n, _m(t, n, _m(t, n, y, x), x), _m(t, n, z, _m(t, n, x, z))),
    "E23357": lambda t, n, x, y, z: _m(t, n, _m(t, n, _m(t, n, y, x), y), _m(t, n, x, _m(t, n, y, z))),
}

DUAL_EQS = {
    "E17260": ("E28740", lambda t, n, x, y, z: _m(t, n, _m(t, n, _m(t, n, _m(t, n, y, y), x), y), _m(t, n, x, z))),
    "E17286": ("E28626", lambda t, n, x, y, z: _m(t, n, _m(t, n, _m(t, n, _m(t, n, y, x), y), y), _m(t, n, x, z))),
    "E20911": ("E25087", lambda t, n, x, y, z: _m(t, n, _m(t, n, y, _m(t, n, x, _m(t, n, x, y))), _m(t, n, z, z))),
    "E22446": ("E22591", lambda t, n, x, y, z: _m(t, n, _m(t, n, y, _m(t, n, y, x)), _m(t, n, _m(t, n, x, x), z))),
    "E23337": ("E23354", lambda t, n, x, y, z: _m(t, n, _m(t, n, _m(t, n, y, x), y), _m(t, n, x, _m(t, n, x, z)))),
    "E23357": ("E23653", lambda t, n, x, y, z: _m(t, n, _m(t, n, _m(t, n, y, z), x), _m(t, n, z, _m(t, n, x, z)))),
}


def satisfies(fn, t: tuple[int, ...], n: int) -> bool:
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if fn(t, n, x, y, z) != x:
                    return False
    return True


class TestOrder5Table3(unittest.TestCase):
    def test_duality_exact_on_random_tables(self) -> None:
        sample_tables = [
            (0, 1, 1, 0),
            (1, 0, 0, 1),
            (0, 1, 2, 1, 2, 0, 2, 0, 1),
            (1, 2, 0, 2, 1, 0, 0, 1, 2),
        ]
        for t in sample_tables:
            n = 2 if len(t) == 4 else 3
            top = _op(t, n)
            for name, pfn in PRIMARY_EQS.items():
                _, dfn = DUAL_EQS[name]
                for x in range(n):
                    for y in range(n):
                        for z in range(n):
                            self.assertEqual(pfn(top, n, x, z, y), dfn(t, n, x, y, z))

    def test_no_nontrivial_models_n2(self) -> None:
        for name, pfn in PRIMARY_EQS.items():
            cnt = sum(1 for t in itertools.product(range(2), repeat=4) if satisfies(pfn, t, 2))
            self.assertEqual(cnt, 0, f"{name} had {cnt} models of size 2")

    def test_no_nontrivial_models_n3(self) -> None:
        for name, pfn in PRIMARY_EQS.items():
            cnt = sum(1 for t in itertools.product(range(3), repeat=9) if satisfies(pfn, t, 3))
            self.assertEqual(cnt, 0, f"{name} had {cnt} models of size 3")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOrder5Table3)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if res.wasSuccessful() else 1)
