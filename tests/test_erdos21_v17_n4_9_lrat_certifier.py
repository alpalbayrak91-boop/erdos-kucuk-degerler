#!/usr/bin/env python3
"""Unit and soundness tests for Erdos #21 (17, 9, 0, 8) 1,113-orbit LRAT certifier.

Currency/symbol hygiene: USD only, zero ASCII-36 characters.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOL_PATH = REPO_ROOT / "tools" / "erdos21_v17_n4_9_lrat_certifier.py"
MANIFEST_PATH = REPO_ROOT / "artifacts" / "erdos21_v17_n4_9_1113_lrat_manifest.json"

_SPEC = importlib.util.spec_from_file_location("erdos21_v17_n4_9_lrat_certifier", TOOL_PATH)
if _SPEC is None or _SPEC.loader is None:  # pragma: no cover
    raise RuntimeError(f"Unable to load module from {TOOL_PATH}")
certifier = importlib.util.module_from_spec(_SPEC)
sys.modules[_SPEC.name] = certifier
_SPEC.loader.exec_module(certifier)


class TestErdos21V17N4NineLratCertifier(unittest.TestCase):
    def test_zero_chr36_hygiene(self) -> None:
        forbidden = chr(36)
        for path in (TOOL_PATH, pathlib.Path(__file__), MANIFEST_PATH):
            self.assertTrue(path.is_file(), f"Missing expected file: {path}")
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden, text, f"ASCII-36 violation in {path}")

    def test_lrat_kernel_verifier_positive_and_adversarial_rejection(self) -> None:
        clauses = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        drat_lines = ["2 0", "0"]

        py_lrat = certifier.convert_rup_drat_to_lrat_python(2, clauses, drat_lines)
        res_py = certifier.verify_lrat_certificate(2, clauses, py_lrat)
        self.assertTrue(res_py.verified, res_py.reason)
        self.assertGreaterEqual(res_py.add_steps, 2)
        self.assertGreater(res_py.empty_clause_id, 4)

        lrat_dt, used_dt = certifier.convert_drat_to_lrat(2, clauses, drat_lines)
        res_dt = certifier.verify_lrat_certificate(2, clauses, lrat_dt)
        self.assertTrue(res_dt.verified, res_dt.reason)
        if certifier.find_drat_trim_binary() is not None:
            self.assertTrue(used_dt)

        # 1. Satisfiable CNF with bogus empty clause must fail.
        sat_clauses = [[1, 2], [-1, 2]]
        bad_empty = certifier.verify_lrat_certificate(2, sat_clauses, "3 0 1 2 0\n")
        self.assertFalse(bad_empty.verified)

        # 2. Missing / deleted hint ID must fail.
        del_then_use = "4 d 1 0\n5 2 0 1 2 0\n6 0 5 3 4 0\n"
        bad_del = certifier.verify_lrat_certificate(2, clauses, del_then_use)
        self.assertFalse(bad_del.verified)
        self.assertIn("missing_hint", bad_del.reason)

        # 3. Non-unit hint order must fail.
        bad_order = certifier.verify_lrat_certificate(2, clauses, "5 0 1 2 3 4 0\n")
        self.assertFalse(bad_order.verified)
        self.assertIn("non_unit_hint", bad_order.reason)

        # 4. RAT negative hint ID must be strictly rejected.
        bad_rat = certifier.verify_lrat_certificate(2, clauses, "5 2 0 1 -2 0\n6 0 5 3 4 0\n")
        self.assertFalse(bad_rat.verified)
        self.assertIn("rat_hint_forbidden", bad_rat.reason)

        # 5. Proof without empty clause must fail.
        no_empty = certifier.verify_lrat_certificate(2, clauses, "5 2 0 1 2 0\n")
        self.assertFalse(no_empty.verified)
        self.assertEqual(no_empty.reason, "missing_empty_clause")

        # 6. Duplicate / non-monotonic clause ID must fail.
        dup_id = certifier.verify_lrat_certificate(2, clauses, "4 2 0 1 2 0\n5 0 4 3 4 0\n")
        self.assertFalse(dup_id.verified)

        # 7. Out-of-range literal must fail.
        bad_lit = certifier.verify_lrat_certificate(2, clauses, "5 9 0 1 2 0\n6 0 5 3 4 0\n")
        self.assertFalse(bad_lit.verified)

    def test_live_dual_certification_on_zero_and_one_cegar_orbits(self) -> None:
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        certs = manifest["orbit_certificates"]
        r0_rec = next(r for r in certs if r["cegar_rounds"] == 0)
        r1_rec = next(r for r in certs if r["cegar_rounds"] == 1)

        for rec in (r0_rec, r1_rec):
            cm = rec["v4_col_masks"]
            nv, cls, drat, rounds = certifier.encode_v17_n4_9_orbit_static_cnf_and_drat(cm)
            self.assertEqual(rounds, rec["cegar_rounds"])
            self.assertEqual(nv, rec["num_vars"])
            self.assertEqual(len(cls), rec["num_clauses"])

            cnf_txt = certifier.format_dimacs_cnf(nv, cls)
            cnf_sha = hashlib.sha256(cnf_txt.encode("utf-8")).hexdigest()
            self.assertEqual(cnf_sha, rec["cnf_sha256"])

            lrat_txt, _ = certifier.convert_drat_to_lrat(nv, cls, drat)
            ver = certifier.verify_lrat_certificate(nv, cls, lrat_txt)
            self.assertTrue(ver.verified, ver.reason)
            self.assertEqual(ver.add_steps, rec["lrat_add_steps"])
            self.assertEqual(ver.empty_clause_id, rec["empty_clause_id"])

    def test_manifest_1113_completeness_and_cryptographic_hashes(self) -> None:
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        self.assertEqual(manifest["schema_version"], "erdos21.v17.n4_9.lrat_manifest.v1")
        prof = manifest["profile"]
        self.assertEqual((prof["V"], prof["n4"], prof["n2"], prof["n3"]), (17, 9, 0, 8))

        zprofs = manifest["v17_zero_survivor_profiles"]
        self.assertEqual(zprofs["V17_n4_11_tmax2"]["local_excess_survivors"], 0)
        self.assertEqual(zprofs["V17_n4_11_tmax1"]["local_excess_survivors"], 0)
        self.assertEqual(zprofs["V17_n4_10_tmax1"]["local_excess_survivors"], 0)

        cpp_meta = manifest["v17_n4_9_cpp_enumeration"]
        self.assertEqual(cpp_meta["dfs_nodes"], 981690)
        self.assertEqual(cpp_meta["raw_v4_matrices"], 3127)
        self.assertEqual(cpp_meta["local_excess_survivors"], 1113)

        summary = manifest["summary"]
        self.assertEqual(summary["orbits_total"], 1113)
        self.assertEqual(summary["unsat_certified"], 1113)
        self.assertEqual(summary["sat_found"], 0)
        self.assertEqual(summary["zero_cegar_orbits"], 738)
        self.assertEqual(summary["one_cegar_orbits"], 375)
        self.assertEqual(summary["drat_trim_rup_only_verified_count"], 1113)
        self.assertEqual(summary["python_lrat_kernel_verified_count"], 1113)
        self.assertEqual(summary["rat_lemmas_total"], 0)

        certs = manifest["orbit_certificates"]
        self.assertEqual(len(certs), 1113)

        for expected_idx, rec in enumerate(certs):
            self.assertEqual(rec["orbit_index"], expected_idx)
            masks = rec["v4_col_masks"]
            self.assertEqual(len(masks), 12)
            self.assertTrue(all(0 <= m < 512 for m in masks))
            self.assertEqual(sum(int(m).bit_count() for m in masks), 36)
            self.assertIn(rec["cegar_rounds"], (0, 1))
            self.assertTrue(rec["drat_trim_rup_verified"])
            self.assertTrue(rec["python_lrat_kernel_verified"])
            self.assertGreaterEqual(rec["lrat_add_steps"], 1)
            self.assertGreater(rec["empty_clause_id"], rec["num_clauses"])

        orbits_canon = "\n".join(
            " ".join(str(x) for x in r["v4_col_masks"]) for r in certs
        ) + "\n"
        self.assertEqual(
            hashlib.sha256(orbits_canon.encode("utf-8")).hexdigest(),
            summary["orbits_canonical_sha256"],
        )

        pair_chain = "\n".join(
            f"{r['orbit_index']}:{r['cnf_sha256']}:{r['lrat_sha256']}" for r in certs
        ) + "\n"
        self.assertEqual(
            hashlib.sha256(pair_chain.encode("utf-8")).hexdigest(),
            summary["aggregate_cnf_lrat_sha256"],
        )


if __name__ == "__main__":
    unittest.main()
