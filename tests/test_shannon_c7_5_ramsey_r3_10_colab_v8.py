import json
import pathlib
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_colab_v8 as v8


class TestShannonRamseyColabV8(unittest.TestCase):
    def test_all_11_nonabelian_order40_groups_distinct_and_valid(self):
        groups = v8.build_all_11_nonabelian_order_40_groups()
        self.assertEqual(len(groups), 11)
        fps = set()
        for name, mul in groups.items():
            self.assertTrue(all(mul(0, x) == x and mul(x, 0) == x for x in range(40)), name)
            self.assertFalse(all(mul(x, y) == mul(y, x) for x in range(40) for y in range(40)), name)
            fps.add(v8.group_isomorphism_fingerprint(mul, 40))
        self.assertEqual(len(fps), 11)

    def test_fast_nonabelian_order40_cayley_exact_reproduction(self):
        groups = v8.build_all_11_nonabelian_order_40_groups()
        r_sd2 = v8.certify_order40_cayley_group("Z5_sd2_Z8", groups["Z5_sd2_Z8"])
        self.assertEqual(r_sd2["tf_d8_9_checked"], 950)
        self.assertEqual(r_sd2["r3_10_witnesses"], 0)
        r_q8 = v8.certify_order40_cayley_group("Z5_x_Q8", groups["Z5_x_Q8"])
        self.assertEqual(r_q8["tf_d8_9_checked"], 1452)
        self.assertEqual(r_q8["r3_10_witnesses"], 0)

    def test_order40_nonabelian_certificate_integrity(self):
        cert_path = (
            REPO_ROOT
            / "data"
            / "verified_witnesses"
            / "strat_845061a8d6_order40_nonabelian_cayley_nonexistence.json"
        )
        self.assertTrue(cert_path.exists())
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        self.assertEqual(cert["distinct_nonabelian_isomorphism_classes"], 11)
        self.assertEqual(sum(g["tf_d8_9_checked"] for g in cert["groups"]), 1330780)
        self.assertEqual(cert["total_triangle_free_d8_9_checked"], 1330780)
        self.assertEqual(cert["total_r3_10_witnesses"], 0)

    def test_ramsey_n40_deg9_i10_21_near_witness_verified(self):
        art_path = (
            REPO_ROOT
            / "adaylar"
            / "STRAT-845061A8D6"
            / "strat_845061a8d6_shannon_ramsey_v8_results.json"
        )
        self.assertTrue(art_path.exists())
        data = json.loads(art_path.read_text(encoding="utf-8"))
        nw = data["ramsey_r3_10_n40_kempe_tabu_v8"]["new_repo_best_deg9_near_witness"]
        ver = v8.independent_verify_ramsey_graph(nw["adj_masks"], k=10)
        self.assertTrue(ver["symmetric_loopless"])
        self.assertEqual(ver["triangles"], 0)
        self.assertEqual(ver["edges"], 178)
        self.assertLessEqual(ver["deg_max"], 9)
        self.assertTrue(ver["degree_valid_le_k_minus_1"])
        self.assertEqual(ver["exact_Ik"], 21)
        self.assertEqual(ver["sha256_16"], "07cb1f65bea6f488")
        self.assertFalse(ver["valid_r3_k_witness"])

    def test_shannon_c7_5_362_codewords_verified(self):
        art_path = (
            REPO_ROOT
            / "adaylar"
            / "STRAT-845061A8D6"
            / "strat_845061a8d6_shannon_ramsey_v8_results.json"
        )
        data = json.loads(art_path.read_text(encoding="utf-8"))
        c7 = data["shannon_c7_5_target_368"]["chvatal_gomory_cpsat_lns"]
        ver = v8.independent_verify_c7_code(c7["codewords"], dim=5)
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["size"], 362)
        self.assertEqual(ver["sha256_16"], "00d758ab5c5045cf")

    def test_notebook_v8_valid_nbformat_and_zero_dollar_symbol(self):
        p = REPO_ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v8.ipynb"
        self.assertTrue(p.exists())
        raw = p.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw)
        nb = json.loads(raw)
        self.assertEqual(nb.get("nbformat"), 4)
        self.assertGreaterEqual(len(nb.get("cells", [])), 4)

    def test_strict_routing_verified_vs_candidate(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            p_cand = v8.route_witness_artifact(root, "STRAT-845061A8D6", "cand", {"ok": False}, False)
            p_ver = v8.route_witness_artifact(root, "STRAT-845061A8D6", "ver", {"ok": True}, True)
            self.assertIn("adaylar", p_cand.parts)
            self.assertIn("verified_witnesses", p_ver.parts)


if __name__ == "__main__":
    unittest.main()
