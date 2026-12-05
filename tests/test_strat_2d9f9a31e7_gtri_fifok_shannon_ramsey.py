import csv
import hashlib
import json
import pathlib
import unittest
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestStrat2d9f9a31e7GtriFifoKShannonRamsey(unittest.TestCase):
    def test_lean_file_present_and_clean(self):
        p = ROOT / "formal" / "G_tri_L_fifoK_universal_plateau.lean"
        self.assertTrue(p.exists())
        txt = p.read_text(encoding="utf-8")
        self.assertIn("theorem fifoK_g_tri_unique", txt)
        self.assertIn("theorem g_tri_fifoK_universal_plateau", txt)
        self.assertIn("theorem g_tri_5_n8_plateau_and_k4_drop", txt)
        self.assertNotIn("sorry", txt.split("-/")[1])
        self.assertNotIn("decide", txt.split("-/")[1])

    def test_gtri_exact_csv_L4_30(self):
        p = ROOT / "data" / "g_tri_L_exact_closed_form_L4_30_strat_2d9f9a31e7.csv"
        self.assertTrue(p.exists())
        rows = list(csv.DictReader(p.open(encoding="utf-8")))
        self.assertEqual(len(rows), 27)
        for r in rows:
            L = int(r["L"])
            self.assertEqual(int(r["n"]), L + 3)
            self.assertEqual(Fraction(r["H0_exact"]), Fraction(4 * L + 14, 3))
            self.assertEqual(Fraction(r["H1_exact"]), Fraction(3 * L + 12, 4))
            self.assertEqual(Fraction(r["H2_exact"]), Fraction(24 * L + 73, 28))
            if L >= 5:
                self.assertEqual(Fraction(r["H3_exact"]), Fraction(24 * L + 73, 28))
            if L >= 6:
                self.assertEqual(Fraction(r["H4_exact"]), Fraction(24 * L + 73, 28))
        # Exact wrapping drops
        self.assertEqual(Fraction(rows[0]["H3_exact"]), Fraction(179, 32))
        self.assertEqual(Fraction(rows[1]["H4_exact"]), Fraction(787, 122))

    def test_shannon_c7_5_v11_json(self):
        p = ROOT / "data" / "verified_witnesses" / "strat_2d9f9a31e7_shannon_c7_5_cpsat_results.json"
        self.assertTrue(p.exists())
        d = json.loads(p.read_text(encoding="utf-8"))
        words = d["codewords"]
        self.assertEqual(len(words), 367)
        self.assertEqual(d["best_size"], 367)
        self.assertEqual(d["conflicts"], 0)
        # Verify pairwise independence in C_7^5
        for i in range(len(words)):
            wi = words[i]
            for j in range(i + 1, len(words)):
                wj = words[j]
                adj = all(((wi[k] - wj[k]) % 7) in (0, 1, 6) for k in range(5))
                self.assertFalse(adj)

    def test_ramsey_r3_10_n40_v11_json(self):
        p = ROOT / "data" / "verified_witnesses" / "strat_2d9f9a31e7_ramsey_r3_10_n40_search_results.json"
        self.assertTrue(p.exists())
        d = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(d["n"], 40)
        self.assertEqual(d["k"], 10)
        self.assertFalse(d["valid_r3_10_witness_found"])
        for key, exp_edges, exp_i10, exp_dmax in [
            ("best_tf_general", 179, 19, 10),
            ("best_deg9_valid", 178, 21, 9),
        ]:
            g = d[key]
            masks = g["adj_masks"]
            self.assertEqual(len(masks), 40)
            self.assertEqual(g["edges"], exp_edges)
            self.assertEqual(g["exact_I10"], exp_i10)
            self.assertEqual(g["deg_max"], exp_dmax)
            self.assertEqual(g["triangles"], 0)
            # Independently verify triangle-free & symmetry
            for u in range(40):
                self.assertEqual((masks[u] >> u) & 1, 0)
                for v in range(u + 1, 40):
                    if (masks[u] >> v) & 1:
                        self.assertEqual((masks[v] >> u) & 1, 1)
                        self.assertEqual(masks[u] & masks[v], 0)


if __name__ == "__main__":
    unittest.main()
