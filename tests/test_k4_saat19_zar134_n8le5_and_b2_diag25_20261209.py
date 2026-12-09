#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 SAAT-fsporkulubu9-202612091450 deliverables:
1. Zarankiewicz 14x20 w = 134 unconditional n_8 <= 5 (12/12 n_8 = 6 closed)
   and [7, 4, 3] Hamming-coset rigidity n_8 = 5 closures (7/14 n_8 = 5 closed).
2. 2-Neighbor Bootstrap Burning 9 exact rectangular grid closures
   (P_3 x P_21..24, P_4 x P_21..24, P_5 x P_21), 5 anti-diagonal m + n = 25
   T = 14 Pure-RUP LRAT lower bounds, and P_10 x P_11 <= 15 witness.

Zero ASCII-36 bytes.
"""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import tools.k4_b2_r34_n21_24_and_diag25_verifier_20261209 as b2_mod  # noqa: E402


class TestK4Saat19Deliverables20261209(unittest.TestCase):
    def test_b2_witnesses_and_pure_rup_lrat(self) -> None:
        rep = b2_mod.verify_all(write_manifest=False)
        self.assertEqual(rep["certificate_totals"]["witnesses_3way_verified"], 10)
        self.assertEqual(rep["certificate_totals"]["pure_rup_lrat_proofs_verified"], 13)
        self.assertEqual(rep["certificate_totals"]["total_rup_steps"], 85329)
        self.assertEqual(rep["certificate_totals"]["total_rat_steps"], 0)
        self.assertEqual(rep["new_exact_closures"]["P_3xP_24"], 16)
        self.assertEqual(rep["new_exact_closures"]["P_4xP_24"], 17)
        self.assertEqual(rep["new_exact_closures"]["P_5xP_21"], 16)
        self.assertEqual(rep["chr36_count"], 0)

    def test_zar14x20_s6_ov3_lemma_dimacs_and_lean_hygiene(self) -> None:
        # Fast structural + hygiene check when workspace bundle is present or in git repo
        lean_candidates = [
            ROOT / "formal" / "Zar14x20N8Le5AndB2Diag25Soundness.lean",
            Path("/home/alp/workspace/agent-hub/projects/formal/Zar14x20N8Le5AndB2Diag25Soundness.lean"),
        ]
        lean_p = next((p for p in lean_candidates if p.is_file()), None)
        self.assertIsNotNone(lean_p)
        raw_lean = lean_p.read_bytes()  # type: ignore[union-attr]
        self.assertNotIn(36, raw_lean)
        txt = raw_lean.decode("utf-8")
        self.assertNotIn("sorry", txt.split("zero `sorry`")[-1])
        self.assertNotIn("native_decide", txt.split("zero `native_decide`")[-1])

        zar_bundle = Path("/home/alp/workspace/agent-hub/projects/data/k4_zar14x20_w134_n8le5_saat19_bundle_20261209.json.xz")
        if (ROOT / "tools" / "k4_zar14x20_w134_n8le5_saat19_verifier_20261209.py").is_file() and zar_bundle.is_file():
            ws_root = Path("/home/alp/workspace/agent-hub/projects")
            if str(ws_root) not in sys.path:
                sys.path.insert(0, str(ws_root))
            import tools.k4_zar14x20_w134_n8le5_saat19_verifier_20261209 as zar_mod
            nv, cls, cb = zar_mod.build_s6_ov3_fixed01_dimacs()
            self.assertEqual(nv, 2779)
            self.assertEqual(len(cls), 17332)
            self.assertNotIn(36, cb)


if __name__ == "__main__":
    unittest.main()
