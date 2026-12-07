import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import shannon_c7_5_nonps365_and_ramsey_z5_v15 as mod


class TestV15NonPS365AndRamseyZ5(unittest.TestCase):
    def _cert_path(self) -> Path:
        return ROOT / "data" / "verified_witnesses" / "strat_849f905c97_v15_nonps365_and_ramsey_z5_cert.json"

    def _nb_path(self) -> Path:
        return ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v15.ipynb"

    def test_01_shannon_non_ps_365_witness_independent_and_sha256(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        sh = cert["shannon_c7_5_v15_non_ps_symmetry_breaking_cert"]["non_ps_symmetry_broken_365_witness"]
        ok, msg, sha = mod.verify_c7_5_independent_set(sh["codewords"])
        self.assertTrue(ok, msg)
        self.assertEqual(len(sh["codewords"]), 365)
        self.assertEqual(sha, sh["sha256"])
        self.assertFalse(mod.is_z2_central_inversion_invariant(sh["codewords"]))

    def test_02_ramsey_z5_8orbit_10reg_exact_reconstruction_and_i10(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        z5 = cert["ramsey_r3_10_n40_v15_z5_8orbit_and_repair_tunnel_cert"]["z5_8orbit_equivariant_156bit_best_10reg"]
        adj = mod.build_z5_8orbit_adj(z5["z5_bits"])
        self.assertEqual(adj, z5["adj_masks"])
        self.assertEqual(mod.count_triangles(adj), 0)
        self.assertEqual(mod.count_edges(adj), 200)
        self.assertEqual(mod.deg_bounds(adj), (10, 10))
        self.assertEqual(mod.count_exact_i10(adj), 175)

    def test_03_ramsey_z5_8orbit_deg9_exact_reconstruction_and_i10(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        z5 = cert["ramsey_r3_10_n40_v15_z5_8orbit_and_repair_tunnel_cert"]["z5_8orbit_equivariant_156bit_deg_le_9"]
        adj = mod.build_z5_8orbit_adj(z5["z5_bits"])
        self.assertEqual(adj, z5["adj_masks"])
        self.assertEqual(mod.count_triangles(adj), 0)
        self.assertEqual(mod.count_edges(adj), 175)
        self.assertEqual(mod.deg_bounds(adj), (8, 9))
        self.assertEqual(mod.count_exact_i10(adj), 993)

    def test_04_full_certificate_verifier(self):
        res = mod.verify_v15_certificate(self._cert_path())
        self.assertEqual(res["shannon_non_ps_size"], 365)
        self.assertEqual(res["ramsey_z5_8orbit_10reg_exact_i10"], 175)
        self.assertEqual(res["ramsey_z5_8orbit_deg9_exact_i10"], 993)

    def test_05_colab_v15_notebook_valid_json(self):
        nb = json.loads(self._nb_path().read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 5)
        joined = "\n".join("".join(c.get("source", [])) for c in nb["cells"])
        self.assertIn("STRAT-849F905C97", joined)
        self.assertIn("omp_get_thread_num", joined)
        self.assertIn("build_z5_8orbit", joined)

    def test_06_currency_usd_only(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        self.assertEqual(cert["currency"], "USD")
        self.assertEqual(cert["spent_usd"], 0.0)


if __name__ == "__main__":
    unittest.main()
