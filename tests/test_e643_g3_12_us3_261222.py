import hashlib
import itertools
import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
PKG = ROOT / "e643" / "g3_12_us3_261222"


class TestErdos643G312Package(unittest.TestCase):
    def test_manifest_integrity_and_scope(self) -> None:
        manifest = json.loads((PKG / "manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(manifest["problem"], "ERDOS-643")
        self.assertEqual(manifest["status"], "BNB_COMPLETE_PARTIAL_LRAT")
        self.assertFalse(manifest["full_lrat_coverage"])

        slices = manifest["slices"]
        self.assertEqual(slices["delta_11"]["canonical_total"], 1)
        self.assertEqual(slices["delta_12"]["canonical_total"], 28259)
        self.assertEqual(slices["delta_13"]["canonical_total"], 75415)
        self.assertEqual(slices["delta_14"]["canonical_total"], 192788)

        tot = manifest["totals"]
        self.assertEqual(tot["canonical_leaves_all"], 296463)
        self.assertEqual(tot["lrat_verified_total"] + tot["bnb_only_total"], 296463)
        self.assertEqual(tot["lrat_verified_total"], 14)
        self.assertEqual(tot["bnb_only_total"], 296449)
        self.assertEqual(tot["unresolved_all"], 0)
        self.assertEqual(tot["sat_found"], 0)

        d12 = slices["delta_12"]
        self.assertEqual(
            d12["pass1_bnb_cap200k"]
            + d12["pass2_bnb_cap5m"]
            + d12["pass3_bnb_cap25m"]
            + d12["pass4_lrat_only"]
            + d12["pass4_hardest10_total"],
            28259,
        )

    def test_s12_58_edge_witness_all_924_6subsets(self) -> None:
        manifest = json.loads((PKG / "manifest.json").read_text(encoding="utf-8"))
        triples = [tuple(t) for t in manifest["lower_bound_witness"]["triples"]]
        tset = set(triples)
        self.assertEqual(len(tset), 58)
        for u in itertools.combinations(range(12), 6):
            us = set(u)
            u0 = u[0]
            hits = 0
            for c in itertools.combinations(u[1:], 2):
                a = tuple(sorted((u0,) + c))
                b = tuple(sorted(us - set(a)))
                if a in tset and b in tset:
                    hits += 1
            self.assertLessEqual(hits, 1, f"Admissibility violation on {u}")

    def test_s11_lrat_sha256_and_empty_clause(self) -> None:
        manifest = json.loads((PKG / "manifest.json").read_text(encoding="utf-8"))
        lrat_p = PKG / "s11_ext_ge11.lrat"
        raw = lrat_p.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        inv = {x["file"]: x for x in manifest["lrat_inventory"]}
        self.assertIn("s11_ext_ge11.lrat", inv)
        self.assertEqual(sha, inv["s11_ext_ge11.lrat"]["sha256"])
        self.assertEqual(len(raw), inv["s11_ext_ge11.lrat"]["bytes"])
        last_toks = raw.decode("ascii").strip().splitlines()[-1].split()
        self.assertGreaterEqual(len(last_toks), 3)
        self.assertTrue(last_toks[0].isdigit())
        self.assertEqual(last_toks[1], "0")
        self.assertEqual(last_toks[-1], "0")

    def test_drat_vs_lrat_50leaf_benchmark(self) -> None:
        lines = [l for l in (PKG / "bench_dvl_d14.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
        self.assertEqual(len(lines), 50)
        recs = [json.loads(l) for l in lines]
        for r in recs:
            self.assertEqual(r["sat_rc"], 20)
            self.assertTrue(r["drat_ok"])
            self.assertTrue(r["lrat_ok"])
            self.assertGreater(r["drat_gz_b"], 0)
            self.assertGreater(r["lrat_gz_b"], 0)

    def test_drat_vs_lrat_100leaf_summary(self) -> None:
        d13_lines = [l for l in (PKG / "bench_dvl_d13.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
        self.assertEqual(len(d13_lines), 50)
        for l in d13_lines:
            r = json.loads(l)
            self.assertEqual(r["sat_rc"], 20)
            self.assertTrue(r["drat_ok"])
            self.assertTrue(r["lrat_ok"])
        summary = json.loads((PKG / "bench_drat_vs_lrat_100.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["results"]["delta_14"]["ok"], 50)
        self.assertEqual(summary["results"]["delta_13"]["ok"], 50)

    def test_gdd_f2_summary(self) -> None:
        gdd = json.loads((PKG / "gdd_f2_summary.json").read_text(encoding="utf-8"))
        new = gdd["new_coupled_search_turn4"]
        self.assertEqual(new["new_total_bibds"], 10905)
        self.assertEqual(new["new_sat"], 0)
        self.assertEqual(new["new_unsat"], 10905)
        self.assertEqual(
            new["Z_7_plus_Z_7_plus_inf_P2"]["bibds_found"]
            + new["Z_5_3xZ5_9profiles"]["bibds_found"]
            + new["Z_3_5xZ3"]["bibds_found"],
            10905,
        )


if __name__ == "__main__":
    unittest.main()
