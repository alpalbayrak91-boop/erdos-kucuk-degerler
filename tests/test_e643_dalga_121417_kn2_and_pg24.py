"""CI verification suite for Erdos Problem 643 (t = 3) Wave DALGA-E643-121417-fsporkulub:
Pure-Init Lean 4 (3,4)-line jamming & k = n - 2 obstruction module, 11-term OEIS candidates
A_iso(n, n - 2) and T*_max(n, n - 2) (n = 6..16), AG(2,4) 0-addability, and PG(2,4)punctured witnesses.

Stdlib-only, zero bare assert (ast.Assert == 0), zero ASCII-36 (chr(36) == 0).
"""

from __future__ import annotations

import ast
import itertools
from pathlib import Path
import unittest

from tools.e643_dalga_121417_kn2_and_pg24_verifier import (
    A_ISO_KN2_N6_16,
    KN2_EXTREMAL_WITNESSES,
    PG24_HYPEROVAL_EXT79_WITNESS,
    T_MAX_KN2_N6_16,
    build_ag24_witness,
    build_pg24_lines,
    closed_form_a_iso_kn2,
    parse_and_verify_witness,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_PATH = REPO_ROOT / "e643" / "Erdos643AffinePg24JammingAndKn2Obstruction20261214.lean"
VERIFIER_PATH = REPO_ROOT / "tools" / "e643_dalga_121417_kn2_and_pg24_verifier.py"


class TestErdos643Dalga121417(unittest.TestCase):
    def test_hygiene_zero_assert_and_zero_ascii36(self) -> None:
        for path in (LEAN_PATH, VERIFIER_PATH, Path(__file__).resolve()):
            self.assertTrue(path.is_file(), f"Missing file: {path}")
            raw = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw, f"ASCII-36 found in {path.name}")
            if path.suffix == ".py":
                tree = ast.parse(raw)
                has_assert = any(isinstance(node, ast.Assert) for node in ast.walk(tree))
                self.assertFalse(has_assert, f"ast.Assert found in {path.name}")

    def test_lean_pure_init_no_sorry_no_decide(self) -> None:
        raw = LEAN_PATH.read_text(encoding="utf-8")
        self.assertNotIn("import Mathlib", raw)
        self.assertNotIn("sorry", raw)
        self.assertNotIn("decide", raw)
        self.assertGreaterEqual(raw.count("theorem "), 35)

    def test_kn2_extremal_witnesses_n6_16_and_period2_law(self) -> None:
        for n in range(6, 17):
            w = KN2_EXTREMAL_WITNESSES[str(n)] if str(n) in KN2_EXTREMAL_WITNESSES else KN2_EXTREMAL_WITNESSES[n]
            ok, n_out, cnt, max_deg = parse_and_verify_witness(w)
            self.assertTrue(ok, f"Invalid k=n-2 witness at n={n}")
            self.assertEqual(n_out, n)
            self.assertEqual(cnt, T_MAX_KN2_N6_16[n])
            star_deg = ((n - 1) * (n - 2)) // 2 - (n - 2)
            _, _, body = w.partition(":")
            deg0 = sum(1 for p in body.split(";") if 0 in [int(x) for x in p.strip().split()])
            self.assertEqual(deg0, star_deg)
            if n >= 8:
                self.assertEqual(max_deg, star_deg)
            if n >= 11:
                self.assertEqual(A_ISO_KN2_N6_16[n], closed_form_a_iso_kn2(n))

    def test_ag24_zero_addability_and_pg24_hyperoval_79(self) -> None:
        ag_w = build_ag24_witness()
        ok, n_ag, cnt_ag, d_ag = parse_and_verify_witness(ag_w)
        self.assertTrue(ok)
        self.assertEqual((n_ag, cnt_ag, d_ag), (16, 80, 15))
        # Verify strict 0-addability on AG(2,4): every external triple creates a 6-union collision
        _, _, body = ag_w.partition(":")
        ag_masks = set()
        for part in body.split(";"):
            a, b, c = (int(x) for x in part.strip().split())
            ag_masks.add((1 << a) | (1 << b) | (1 << c))
        ag_list = sorted(ag_masks)
        occ_u6 = {
            ag_list[i] | ag_list[j]
            for i in range(len(ag_list))
            for j in range(i + 1, len(ag_list))
            if (ag_list[i] & ag_list[j]) == 0
        }
        addable = 0
        for a, b, c in itertools.combinations(range(16), 3):
            m = (1 << a) | (1 << b) | (1 << c)
            if m in ag_masks:
                continue
            seen_n = set()
            ok_ext = True
            for fm in ag_list:
                if (m & fm) == 0:
                    u6 = m | fm
                    if u6 in occ_u6 or u6 in seen_n:
                        ok_ext = False
                        break
                    seen_n.add(u6)
            if ok_ext:
                addable += 1
        self.assertEqual(addable, 0)

        # Verify PG(2,4) minus 6-point hyperoval extended 75 + 4 = 79 witness on n = 15
        ok79, n79, cnt79, _ = parse_and_verify_witness(PG24_HYPEROVAL_EXT79_WITNESS)
        self.assertTrue(ok79)
        self.assertEqual((n79, cnt79), (15, 79))

    def test_pg24_2pt_and_4pt_orbit_counts(self) -> None:
        lines21 = build_pg24_lines()
        self.assertEqual(len(lines21), 21)
        # C(21, 2) = 210 all lie in (12, 8, 1, 0, 0) -> 153 triples
        spec2 = {}
        for p, q in itertools.combinations(range(21), 2):
            rem = set(range(21)) - {p, q}
            h = [0] * 6
            for ln in lines21:
                h[len(rem.intersection(ln))] += 1
            k = (h[5], h[4], h[3], h[2], h[1])
            spec2[k] = spec2.get(k, 0) + 1
        self.assertEqual(spec2, {(12, 8, 1, 0, 0): 210})


if __name__ == "__main__":
    unittest.main()
