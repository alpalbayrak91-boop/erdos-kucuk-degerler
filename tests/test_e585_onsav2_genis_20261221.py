#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for Erdos #585 IS-E585-ONSAV2-GENIS & KONU-1 PG17 SQL Rewriter."""
from __future__ import annotations

import ast
import importlib.util
import pathlib
import unittest

_HERE = pathlib.Path(__file__).resolve().parent
_MOD_PATH = None
for _cand in (
    _HERE / "e585_onsav2_genis_20261221.py",
    _HERE.parent / "e585" / "e585_onsav2_genis_20261221.py",
    _HERE.parent / "tools" / "e585_onsav2_genis_20261221.py",
    _HERE.parent.parent / "e585" / "e585_onsav2_genis_20261221.py",
):
    if _cand.is_file():
        _MOD_PATH = _cand
        break

if _MOD_PATH is None:
    raise FileNotFoundError("e585_onsav2_genis_20261221.py not found")

_SPEC = importlib.util.spec_from_file_location("e585_onsav2_genis_20261221", _MOD_PATH)
if _SPEC is None or _SPEC.loader is None:
    raise ImportError("Failed to load spec for e585_onsav2_genis_20261221")
mod = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(mod)


class TestOnsav1ConverseAndCensus(unittest.TestCase):
    def test_source_hygiene_no_ascii36_or_assert(self) -> None:
        for path in (pathlib.Path(mod.__file__), pathlib.Path(__file__)):
            src = path.read_text(encoding="utf-8")
            self.assertEqual(src.count(chr(36)), 0)
            tree = ast.parse(src)
            has_assert = any(isinstance(n, ast.Assert) for n in ast.walk(tree))
            self.assertFalse(has_assert)

    def test_h16_girth5_and_dual_engine_no_4regular(self) -> None:
        rep = mod.verify_onsav1_h16_converse_witness()
        self.assertEqual(rep["k"], 16)
        self.assertEqual(rep["edges_H"], 28)
        self.assertEqual(rep["girth"], 5)
        self.assertEqual(rep["H16_g6"], "Osa?a?PO?ScD@oAO?e@CB")
        self.assertEqual(rep["K2vH16_g6"], "Qsa?a?PO?ScD@oAO?e@CB~~~~~w")
        self.assertEqual(rep["proper_subsets_4_to_15_checked"], 64838)
        self.assertFalse(rep["has_4regular_in_K2_join"])
        self.assertGreater(int(rep["subset_cores_deg_ge_4_checked"]), 3000)

    def test_python_canonical_census_and_relaxed_split_identity(self) -> None:
        res = mod.enumerate_onsav1_and_relaxed_python(max_k_o1=9, max_k_r1=8)
        self.assertEqual(
            tuple(res["a_O1"]),
            (1, 2, 3, 6, 11, 23, 48, 114, 293),
        )
        self.assertEqual(sum(res["a_O1"]), 501)
        self.assertEqual(
            tuple(res["a_R1"]),
            (1, 2, 3, 7, 14, 37, 103, 380),
        )
        self.assertEqual(
            tuple(res["c_R1"]),
            (0, 0, 0, 1, 3, 14, 55, 266),
        )
        for idx in range(8):
            self.assertEqual(res["a_R1"][idx] - res["c_R1"][idx], res["a_O1"][idx])

    def test_cpp_full_census_k12_and_k10(self) -> None:
        cpp = mod.run_cpp_full_census_if_available()
        if cpp is None:
            self.skipTest("g++ compiler unavailable in current container")
        self.assertEqual(tuple(cpp["a_O1_1_to_12"]), mod.A006787_EXPECTED_1_TO_12)
        self.assertEqual(sum(cpp["a_O1_1_to_12"]), 16399)
        self.assertEqual(tuple(cpp["a_R1_1_to_10"]), mod.RELAXED_A_R1_EXPECTED_1_TO_10)
        self.assertEqual(tuple(cpp["c_R1_1_to_10"]), mod.RELAXED_C_R1_EXPECTED_1_TO_10)
        for idx in range(10):
            self.assertEqual(
                cpp["a_R1_1_to_10"][idx] - cpp["c_R1_1_to_10"][idx],
                cpp["a_O1_1_to_12"][idx],
            )


class TestOnsav2GeneralizedAndTwinHamiltonian(unittest.TestCase):
    def test_shared_apex_realized_bipartite_witness(self) -> None:
        rep = mod.build_shared_apex_realized_bipartite_witness()
        self.assertEqual((rep["a"], rep["b"], rep["e"]), (13, 14, 50))
        self.assertEqual((rep["dA"], rep["dB"]), (2, 6))
        self.assertEqual(len(rep["shared_apex_B_vertices"]), 2)

    def test_second_neighborhood_deficit_kills_even_r_kst_survivors(self) -> None:
        # For every even r >= 6, (a, b) = (r^2 - r - 1, r^2 - r) with (dA, dB) = (r/2, 3r/2)
        # survives both linear KST tangent inequalities, yet is refuted by our deficit law!
        for r in (6, 8, 10, 12, 14, 20):
            a = r * r - r - 1
            b = r * r - r
            d_a = r // 2
            d_b = (3 * r) // 2
            e = r * a - d_a
            self.assertEqual(e, r * b - d_b)
            self.assertEqual(d_a + d_b, 2 * r)
            # Linear KST tangents both hold (so KST alone CANNOT refute this pair!):
            kst_b_lhs = 2 * ((r - 1) * e - ((r * (r - 1)) // 2) * b)
            self.assertLessEqual(kst_b_lhs, a * (a - 1))
            kst_a_lhs = 2 * ((r - 1) * e - ((r * (r - 1)) // 2) * a)
            self.assertLessEqual(kst_a_lhs, b * (b - 1))
            # Second-Neighborhood Deficit Law strictly fails on BOTH sides for r >= 6:
            def_b_lhs = (b - d_b) * (r * r - r + 1 - b)
            def_b_rhs = (r - 1) * d_a
            self.assertGreater(def_b_lhs, def_b_rhs)
            self.assertEqual(def_b_lhs - def_b_rhs, (r * (r - 4)) // 2)

    def test_twin_hamiltonian_spectrum_all_k_23_to_60(self) -> None:
        results = [mod.build_and_verify_onsav2_twin_hamiltonian_k(k) for k in range(23, 61)]
        self.assertEqual(len(results), 38)
        self.assertEqual(results[0], {"k": 23, "u_used": 2, "cycle_length": 25, "edges_H": 42})
        self.assertEqual(results[1], {"k": 24, "u_used": 2, "cycle_length": 26, "edges_H": 45})
        self.assertEqual(results[2], {"k": 25, "u_used": 1, "cycle_length": 26, "edges_H": 48})
        self.assertEqual(results[3], {"k": 26, "u_used": 0, "cycle_length": 26, "edges_H": 52})

    def test_all_r_galois_threshold_witnesses(self) -> None:
        rows = [mod.build_and_verify_all_r_threshold_witness(r) for r in (2, 3, 4, 5, 6, 8, 9, 10)]
        self.assertEqual([d["k_min"] for d in rows], [1, 2, 23, 40, 60, 112, 144, 180])
        self.assertEqual([d["edges_H"] for d in rows], [0, 1, 42, 96, 175, 441, 640, 891])


class TestKonu1Pg17CiktiArsivSqlRewriter(unittest.TestCase):
    def test_rewrites_standard_and_aliased_queries_and_is_idempotent(self) -> None:
        q1 = (
            "SELECT id, paket_kodu, baslik, eklendi, left(govde, 240) AS ozet "
            "FROM public.alplab_cikti_arsiv "
            "WHERE fts @@ plainto_tsquery('simple', '585') "
            "ORDER BY eklendi DESC LIMIT 12;"
        )
        rw1, ch1, rule1 = mod.rewrite_cikti_arsiv_fts_order_by_materialized(q1)
        self.assertTrue(ch1)
        self.assertEqual(rule1, "alplab_cikti_arsiv:fts_order_by_eklendi->materialized_cte")
        self.assertIn("WITH _arsiv_fts_mat AS MATERIALIZED (", rw1)
        self.assertIn("ORDER BY eklendi DESC LIMIT 12", rw1)
        # Idempotency check
        rw1_b, ch1_b, reason1_b = mod.rewrite_cikti_arsiv_fts_order_by_materialized(rw1)
        self.assertFalse(ch1_b)
        self.assertEqual(reason1_b, "already_cte")
        self.assertEqual(rw1_b, rw1)

    def test_injects_sort_eklendi_when_missing_from_projection(self) -> None:
        q2 = (
            "SELECT a.paket_kodu, left(a.govde, 200) "
            "FROM alplab_cikti_arsiv a "
            "WHERE a.fts @@ plainto_tsquery('simple', 'onsav') "
            "ORDER BY a.eklendi ASC NULLS LAST LIMIT 5 OFFSET 10"
        )
        rw2, ch2, _ = mod.rewrite_cikti_arsiv_fts_order_by_materialized(q2)
        self.assertTrue(ch2)
        self.assertIn("a.eklendi AS _sort_eklendi", rw2)
        self.assertIn("SELECT paket_kodu, _col_1 FROM _arsiv_fts_mat", rw2)
        self.assertIn("ORDER BY _sort_eklendi ASC NULLS LAST LIMIT 5 OFFSET 10", rw2)

    def test_fail_closed_on_select_star_toast_ilike_join_and_non_fts(self) -> None:
        bad_queries = [
            (
                "SELECT * FROM alplab_cikti_arsiv WHERE fts @@ plainto_tsquery('simple', 'x') ORDER BY eklendi DESC LIMIT 5",
                "select_star_blocked",
            ),
            (
                "SELECT id FROM alplab_cikti_arsiv WHERE fts @@ plainto_tsquery('simple', 'x') AND govde ILIKE '%y%' ORDER BY eklendi DESC LIMIT 5",
                "toast_govde_ilike_blocked",
            ),
            (
                "SELECT id FROM alplab_cikti_arsiv WHERE paket_kodu = 'X' ORDER BY eklendi DESC LIMIT 5",
                "no_fts_predicate",
            ),
            (
                "SELECT a.id FROM alplab_cikti_arsiv a JOIN t ON t.id = a.id WHERE a.fts @@ plainto_tsquery('simple', 'x') ORDER BY a.eklendi DESC LIMIT 5",
                "complex_or_non_readonly",
            ),
        ]
        for sql, expected_reason in bad_queries:
            rw, ch, reason = mod.rewrite_cikti_arsiv_fts_order_by_materialized(sql)
            self.assertFalse(ch)
            self.assertEqual(rw, sql)
            self.assertEqual(reason, expected_reason)


if __name__ == "__main__":
    unittest.main()
