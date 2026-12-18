# SPDX-License-Identifier: MIT
"""Unit & mutation tests for STRAT-771F8478E7 (EYLEM-183436) 3-Vertex 60s CP-SAT
and Unconditional 7-Topology / 803-Triple Closure in erdos-kucuk-degerler.

Compliant with ProofGate gates: zero ast.Assert, zero hardcoded host paths,
zero currency symbols (chr(36) == 0).
"""
from __future__ import annotations

import ast
import copy
import hashlib
import json
import pathlib
import sys
import tempfile
import unittest

ERDOS_ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLS_DIR = ERDOS_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_strat_771f8478e7_ramsey_3vertex_60s as ver_mod  # noqa: E402


class TestStrat771f8478e7Ramsey3Vertex60s(unittest.TestCase):
    def test_code_hygiene_zero_assert_zero_ascii36_zero_host_paths(self) -> None:
        targets = [
            TOOLS_DIR / "verify_strat_771f8478e7_ramsey_3vertex_60s.py",
            pathlib.Path(__file__).resolve(),
            ERDOS_ROOT
            / "formal"
            / "Ramsey3Vertex60sUnconditionalLpCollapse20261218.lean",
        ]
        forbidden_prefix = "/" + "home" + "/"
        for path in targets:
            self.assertTrue(path.is_file(), f"Missing file: {path}")
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            self.assertNotIn(forbidden_prefix, txt)
            if path.suffix == ".py":
                tree = ast.parse(txt)
                assert_nodes = [
                    n for n in ast.walk(tree) if isinstance(n, ast.Assert)
                ]
                self.assertEqual(len(assert_nodes), 0)

    def test_live_modal_witness_bundle_full_referee_verification(self) -> None:
        res = ver_mod.verify_witness_bundle(ver_mod.DEFAULT_WITNESS_JSON)
        self.assertTrue(res["ok"])
        self.assertEqual(res["package_code"], "STRAT-771F8478E7")
        self.assertEqual(res["eylem_id"], 183436)
        self.assertEqual(res["zero_remainder_triples_verified"], 803)
        self.assertEqual(res["exact_7topology_optimal_witnesses_verified"], 16)
        self.assertEqual(res["all_803_zero_remainder_checked"], 803)
        # Verify our two strict primal UB improvements over STRAT-F04365F0EB v5 (18s):
        # [20, 22, 29]: 137 -> 126 (delta 11), [15, 27, 29]: 96 -> 89 (delta 7)
        imp_map = {
            tuple(item["triple"]): int(item["exact_e_ge_1_opt"])
            for item in res["primal_improvements_over_v5_18s"]
        }
        self.assertEqual(imp_map.get((20, 22, 29)), 126)
        self.assertEqual(imp_map.get((15, 27, 29)), 89)

    def test_negative_mutations_fail_closed(self) -> None:
        raw_doc = json.loads(
            ver_mod.DEFAULT_WITNESS_JSON.read_text(encoding="utf-8")
        )

        with tempfile.TemporaryDirectory(prefix="test_771f_mut_") as td:
            tdir = pathlib.Path(td)

            # Mutation 1: Tamper with sidecar SHA-256 -> must raise ValueError
            p1 = tdir / "m1.json"
            p1.write_text(json.dumps(raw_doc, sort_keys=True), encoding="utf-8")
            pathlib.Path(str(p1) + ".sha256").write_text(
                "0" * 64 + "  m1.json\n", encoding="utf-8"
            )
            with self.assertRaises(ValueError):
                ver_mod.verify_witness_bundle(p1)

            # Mutation 2: Corrupt an optimal witness graph outside T={u,v,w} -> must raise ValueError
            doc2 = copy.deepcopy(raw_doc)
            t0 = doc2["verified_e1_optimal_witnesses_16"][0]["triple"]
            non_t = [x for x in range(40) if x not in t0]
            a, b = non_t[0], non_t[1]
            doc2["verified_e1_optimal_witnesses_16"][0]["adj_masks"][a] ^= 1 << b
            doc2["verified_e1_optimal_witnesses_16"][0]["adj_masks"][b] ^= 1 << a
            txt2 = json.dumps(doc2, sort_keys=True)
            sha2 = hashlib.sha256(txt2.encode("utf-8")).hexdigest()
            p2 = tdir / "m2.json"
            p2.write_text(txt2, encoding="utf-8")
            pathlib.Path(str(p2) + ".sha256").write_text(
                f"{sha2}  m2.json\n", encoding="utf-8"
            )
            with self.assertRaises(ValueError):
                ver_mod.verify_witness_bundle(p2)

            # Mutation 3: Falsify exact_opt_e_ge_1 on a witness -> must raise ValueError
            doc3 = copy.deepcopy(raw_doc)
            doc3["verified_e1_optimal_witnesses_16"][0]["exact_opt_e_ge_1"] = 19
            txt3 = json.dumps(doc3, sort_keys=True)
            sha3 = hashlib.sha256(txt3.encode("utf-8")).hexdigest()
            p3 = tdir / "m3.json"
            p3.write_text(txt3, encoding="utf-8")
            pathlib.Path(str(p3) + ".sha256").write_text(
                f"{sha3}  m3.json\n", encoding="utf-8"
            )
            with self.assertRaises(ValueError):
                ver_mod.verify_witness_bundle(p3)


if __name__ == "__main__":
    unittest.main()
