import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import shannon_c7_5_z2sym363_and_ramsey_multiorbit_v14 as mod


class TestV14Z2Sym363AndMultiOrbitRamsey(unittest.TestCase):
    def _cert_path(self) -> Path:
        return ROOT / "data" / "verified_witnesses" / "strat_055999213f_v14_z2sym363_and_multiorbit_ramsey_cert.json"

    def _nb_path(self) -> Path:
        return ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v14.ipynb"

    def test_01_shannon_z2_363_witness_independent_and_symmetric(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        sh = cert["shannon_c7_5_v14_z2_symmetry_breaking_and_kswap_cert"]["z2_central_inversion_363_witness"]
        ok, msg, sha = mod.verify_c7_5_independent_set(sh["codewords"])
        self.assertTrue(ok, msg)
        self.assertEqual(len(sh["codewords"]), 363)
        self.assertEqual(sha, sh["sha256"])
        self.assertTrue(mod.is_z2_central_inversion_invariant(sh["codewords"]))
        self.assertIn([0, 0, 0, 0, 0], sh["codewords"])

    def test_02_ramsey_z10_4orbit_80bit_exact_reconstruction_and_i10(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        z10 = cert["ramsey_r3_10_n40_v14_multiorbit_and_bls_cpsat_cert"]["z10_4orbit_equivariant_80bit"]
        adj = mod.build_z10_4orbit_adj(z10["z10_bits"])
        self.assertEqual(adj, z10["adj_masks"])
        self.assertEqual(mod.count_triangles(adj), 0)
        self.assertEqual(mod.count_exact_i10(adj), z10["best_exact_i10"])
        self.assertEqual(z10["edges"], 180)

    def test_03_ramsey_z8_5orbit_100bit_exact_reconstruction_and_i10(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        z8 = cert["ramsey_r3_10_n40_v14_multiorbit_and_bls_cpsat_cert"]["z8_5orbit_equivariant_100bit"]
        adj = mod.build_z8_5orbit_adj(z8["z8_bits"])
        self.assertEqual(adj, z8["adj_masks"])
        self.assertEqual(mod.count_triangles(adj), 0)
        self.assertEqual(mod.count_exact_i10(adj), z8["best_exact_i10"])
        self.assertEqual(z8["edges"], 180)

    def test_04_full_certificate_verifier(self):
        res = mod.verify_v14_certificate(self._cert_path())
        self.assertEqual(res["shannon_z2_size"], 363)
        self.assertEqual(res["ramsey_z10_4orbit_exact_i10"], 106)
        self.assertEqual(res["ramsey_z8_5orbit_exact_i10"], 352)

    def test_05_colab_v14_notebook_valid_json(self):
        nb = json.loads(self._nb_path().read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 5)
        joined = "\n".join("".join(c.get("source", [])) for c in nb["cells"])
        self.assertIn("STRAT-055999213F", joined)
        self.assertIn("omp_get_thread_num", joined)

    def test_06_currency_usd_only(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        self.assertEqual(cert["currency"], "USD")
        self.assertEqual(cert["spent_usd"], 0.0)


if __name__ == "__main__":
    unittest.main()
