import importlib.util
from pathlib import Path
import unittest


def _load_verifier():
    candidate = Path(__file__).resolve().parents[1] / "tools" / "verify_oeis_70931_3a544a_1_neon_veira8897.py"
    spec = importlib.util.spec_from_file_location("neon_70931", candidate)
    mod = importlib.util.module_from_spec(spec)
    assert spec and spec.loader
    spec.loader.exec_module(mod)
    return mod


class TestOeis70931NeonVerifier(unittest.TestCase):
    def test_exact_terms_and_closed_form(self):
        mod = _load_verifier()
        expected_3_15 = [
            8, 22, 53, 129, 298, 684, 1535, 3415, 7508, 16386, 35497, 76461, 163838
        ]
        expected_3_20 = expected_3_15 + [349528, 742739, 1572867, 3320488, 6990510]
        for idx, n in enumerate(range(3, 8)):
            self.assertEqual(mod.brute_force_sum(n), expected_3_15[idx])
        for idx, n in enumerate(range(3, 13)):
            self.assertEqual(mod.cyclic_dp_sum(n), expected_3_15[idx])
        for idx, n in enumerate(range(3, 21)):
            val, nst = mod.transfer_automaton_sum(n)
            self.assertEqual(val, expected_3_20[idx])
            self.assertEqual(val, mod.closed_form(n))
            if n >= 6:
                self.assertEqual(nst, 13)


if __name__ == "__main__":
    unittest.main()
