import hashlib
import json
import math
import sys
import unittest
from itertools import combinations
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import erdos272_m4_pysat_cpsat_referee as ref


class TestErdos272M4PySatCpSatReferee(unittest.TestCase):
    def test_certificate_integrity_n5_30(self):
        cert_path = REPO_ROOT / "data" / "erdos272_m4_pysat_cpsat_n5_30_cert.json"
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        seq16 = cert["sequence_5_to_20"]
        seq26 = cert["sequence_5_to_30"]
        self.assertEqual(seq16, [0, 9, 17, 24, 33, 42, 52, 63, 75, 88, 102, 117, 134, 151, 169, 188])
        self.assertEqual(len(seq26), 26)
        self.assertEqual(cert["mismatches"], 0)
        self.assertEqual(cert["total_rc2_calls"], 6122)
        self.assertEqual(cert["total_cpsat_calls"], 6122)
        self.assertEqual(cert["oeis_live_api"]["positive_control_A000045"]["top"], "A000045")
        self.assertEqual(cert["oeis_live_api"]["m4_5_to_20"]["count"], 0)
        self.assertEqual(cert["oeis_live_api"]["m4_5_to_30"]["count"], 0)
        self.assertEqual(
            hashlib.sha256(",".join(map(str, seq16)).encode()).hexdigest(),
            cert["sha256_5_to_20"],
        )
        self.assertEqual(
            hashlib.sha256(",".join(map(str, seq26)).encode()).hexdigest(),
            cert["sha256_5_to_30"],
        )
        for row in cert["per_n"]:
            n = row["n"]
            self.assertEqual(row["choose_n_2"], math.comb(n, 2))
            self.assertEqual(row["deficit"], math.comb(n, 2) - row["m4"])
            self.assertTrue(row["raw_verified"])
            if 9 <= n <= 16:
                self.assertEqual(row["deficit"], 3)
            elif n >= 17:
                self.assertEqual(row["deficit"], 2)

    @unittest.skipUnless(ref.HAS_PYSAT and ref.HAS_ORTOOLS, "pysat and ortools required")
    def test_small_n_5_to_9_exact_agreement(self):
        expected = {5: 0, 6: 9, 7: 17, 8: 24, 9: 33}
        for n, exp_val in expected.items():
            if n <= 8:
                best = 0
                for z in range(1, (n + 1) // 2 + 1):
                    i_list = [x - z for x in range(1, n + 1) if x != z]
                    for c_sz in range(4, len(i_list) + 1):
                        for cz in combinations(i_list, c_sz):
                            v1, _ = ref.solve_pysat_rc2(n, z, cz)
                            v2, _ = ref.solve_cpsat(n, z, cz)
                            self.assertEqual(v1, v2)
                            if v1 > best:
                                best = v1
                self.assertEqual(best, exp_val)
            else:
                survs = ref.enumerate_survivors(n, 4, 3)
                best = 0
                best_w = None
                for z, cz in survs:
                    v1, ch1 = ref.solve_pysat_rc2(n, z, cz)
                    v2, _ = ref.solve_cpsat(n, z, cz)
                    self.assertEqual(v1, v2)
                    if v1 > best:
                        best = v1
                        best_w = (z, cz, ch1)
                self.assertEqual(best, exp_val)
                self.assertEqual(ref.verify_raw_family(n, best_w[0], best_w[1], best_w[2]), exp_val)

    @unittest.skipUnless(ref.HAS_PYSAT and ref.HAS_ORTOOLS, "pysat and ortools required")
    def test_n17_phase_transition_witness_raw(self):
        z17, cz17 = 9, (-8, -2, 1, 4)
        v1, ch1 = ref.solve_pysat_rc2(17, z17, cz17)
        v2, _ = ref.solve_cpsat(17, z17, cz17)
        self.assertEqual(v1, 134)
        self.assertEqual(v2, 134)
        self.assertEqual(v1, math.comb(17, 2) - 2)
        self.assertEqual(ref.verify_raw_family(17, z17, cz17, ch1), 134)


if __name__ == "__main__":
    unittest.main()
