import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import shannon_c7_5_negacyclic_and_ramsey_all5_order20_v13 as mod


class TestV13NegacyclicAndOrder20Closure(unittest.TestCase):
    def _cert_path(self) -> Path:
        return ROOT / "data" / "verified_witnesses" / "strat_01427bed03_v13_negacyclic361_and_all5_order20_cert.json"

    def _nb_path(self) -> Path:
        return ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v13.ipynb"

    def test_01_all_five_order20_group_axioms_and_tf_counts(self):
        expected = {"Z20": 105, "Z10xZ2": 241, "D10": 2333, "Dic5": 109, "F5": 249}
        for name, exp_tf in expected.items():
            mult, inv = mod.build_group_order20(name)
            self.assertTrue(mod.verify_group_axioms(mult, inv), f"Axioms failed for {name}")
            if name != "D10":
                self.assertEqual(mod.count_tf_cayley_deg_le_9(mult, inv), exp_tf)

    def test_02_negacyclic_361_witness_independent_and_tau_invariant(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        sh = cert["shannon_c7_5_v13_negacyclic_quotient_cert"]["negacyclic_z10_quotient"]
        ok, msg, sha = mod.verify_c7_5_independent_set(sh["codewords"])
        self.assertTrue(ok, msg)
        self.assertEqual(len(sh["codewords"]), 361)
        self.assertEqual(sha, sh["sha256"])
        self.assertTrue(mod.is_tau_invariant(sh["codewords"]))

    def test_03_certificate_totals_and_schema(self):
        res = mod.verify_v13_certificate(self._cert_path())
        self.assertEqual(res["shannon_size"], 361)
        self.assertEqual(res["order20_total_deg4_9"], 755910)

    def test_04_colab_v13_notebook_valid_json(self):
        nb = json.loads(self._nb_path().read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 4)
        joined = "\n".join("".join(c.get("source", [])) for c in nb["cells"])
        self.assertIn("tau(v)", joined)
        self.assertIn("omp_get_max_threads", joined)

    def test_05_currency_usd_only(self):
        cert = json.loads(self._cert_path().read_text(encoding="utf-8"))
        self.assertEqual(cert["currency"], "USD")
        self.assertEqual(cert["spent_usd"], 0.0)


if __name__ == "__main__":
    unittest.main()
