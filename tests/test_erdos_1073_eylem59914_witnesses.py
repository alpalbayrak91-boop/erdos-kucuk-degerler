import hashlib
import json
import unittest
from pathlib import Path

from tools.erdos_1073_eylem59914_parametric_scan import (
    CURATED_12_NEW_WITNESS_SPECS,
    EXISTING_8_WITNESSES,
    build_verified_artifact,
    independent_verify_witness,
    is_prime_deterministic,
    parametric_scan,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestErdos1073Eylem59914Witnesses(unittest.TestCase):
    def test_12_new_witnesses_independently_verified_and_disjoint(self):
        self.assertGreaterEqual(len(CURATED_12_NEW_WITNESS_SPECS), 3)
        seen_u = set()
        for spec in CURATED_12_NEW_WITNESS_SPECS:
            res = independent_verify_witness(
                u=int(spec["u"]),
                n=int(spec["n"]),
                claimed_factors=spec["factors"],
                witness_id=str(spec["id"]),
                category=str(spec["category"]),
                lean_trust0_covered=bool(spec["lean_trust0"]),
            )
            self.assertEqual(res.status, "DOGRULANMIS", f"{spec['id']} failed: {res.reason}")
            self.assertTrue(res.is_new_beyond_8)
            self.assertNotIn(res.u, EXISTING_8_WITNESSES)
            self.assertNotIn(res.u, seen_u)
            seen_u.add(res.u)
            self.assertTrue(res.all_factors_prime)
            self.assertTrue(res.product_matches_u)
            self.assertTrue(res.direct_mod_zero)
            self.assertTrue(res.crt_prime_power_mod_zero)
            self.assertTrue(res.sq_bound_ok)
            self.assertTrue(res.omega_power_bound_ok)
            self.assertTrue(res.min25_bound_ok)

    def test_wilson_prime_sharpness_and_omega6_present(self):
        w_wilson = independent_verify_witness(316969, 562, [[563, 2]], "W08", "wilson_prime_sharpness", True)
        self.assertEqual(w_wilson.status, "DOGRULANMIS")
        self.assertTrue(w_wilson.is_wilson_sharp)
        self.assertEqual(w_wilson.ratio_u_over_n_plus_1_sq, 1.0)

        w_om6 = independent_verify_witness(
            8265569903697378699772183,
            1662,
            [[1663, 1], [8677, 1], [9103, 1], [10651, 1], [43427, 1], [136043, 1]],
            "W12",
            "omega_6_parametric_scan",
            True,
        )
        self.assertEqual(w_om6.status, "DOGRULANMIS")
        self.assertEqual(w_om6.omega, 6)

    def test_negative_cases_rejected(self):
        for u, n, fl in [
            (7, 3, [[7, 1]]),
            (24, 4, [[2, 3], [3, 1]]),
            (15, 4, [[3, 1], [5, 1]]),
            (1037, 15, [[17, 1], [61, 1]]),
            (1037, 16, [[17, 1], [62, 1]]),
        ]:
            res = independent_verify_witness(u, n, fl)
            self.assertEqual(res.status, "REDDEDILMIS")

    def test_parametric_scan_small_band(self):
        scan = parametric_scan(n_max=30, prime_bound=1000)
        pp_us = {r["u"] for r in scan["prime_power_witnesses"]}
        self.assertIn(25, pp_us)
        self.assertIn(121, pp_us)
        self.assertIn(169, pp_us)
        self.assertIn(2209, pp_us)
        self.assertIn(5041, pp_us)

    def test_json_artifact_and_notebook_integrity(self):
        json_path = REPO_ROOT / "data" / "verified_witnesses" / "erdos_1073_eylem59914_witnesses.json"
        self.assertTrue(json_path.exists())
        data = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertEqual(data["package_code"], "STRAT-D7192EB9B3")
        self.assertEqual(data["currency"], "USD")
        self.assertTrue(data["all_verified"])
        self.assertEqual(data["new_verified_witnesses_count"], 12)
        self.assertIn("kanitlandi", data["proven_vs_open"])
        self.assertIn("acik_kaldi", data["proven_vs_open"])
        self.assertIn("inside_lean_trust0", data["lean_trust0_scope"])
        self.assertIn("outside_lean_trust0", data["lean_trust0_scope"])

        saved_sha = data.pop("sha256")
        calc_sha = hashlib.sha256(json.dumps(data, sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(saved_sha, calc_sha)

        nb_path = REPO_ROOT / "notebooks" / "colab_erdos_1073_parametric_witness_scan.ipynb"
        self.assertTrue(nb_path.exists())
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        self.assertGreaterEqual(len(code_cells), 3)
        self.assertTrue(all(len(c.get("outputs", [])) > 0 for c in code_cells))


if __name__ == "__main__":
    unittest.main()
