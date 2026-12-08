from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = ROOT / "tools"
if TOOLS_DIR.is_dir() and str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import erdos210_boroczky_mod4_eq1_exact as mod  # noqa: E402

FC_REPO = pathlib.Path("/home/alp/workspace/agent-hub/projects/github/formal-conjectures")
PATCH_OLD = ROOT / "formal" / "Erdos210Mod4Eq1_fc_upstream_saat17.patch"
PATCH_CLEAN = ROOT / "patches" / "erdos210_mod4_eq1_fc_upstream_20261208.patch"
LEAN_VERIFIED = ROOT / "formal" / "Erdos210Mod4Eq1Verified20261208.lean"
KAPI_JSON = ROOT / "formal" / "Erdos210Mod4Eq1Verified20261208_kapi_sonuc.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class TestErdos210BoroczkyMod4Eq1PRPackage(unittest.TestCase):
    def test_clean_patch_hygiene_and_git_apply_on_upstream_main(self) -> None:
        self.assertTrue(PATCH_CLEAN.is_file())
        txt = PATCH_CLEAN.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), txt)
        for tok in ("decide", "native_decide", "sorry", "admit", "axiom", "sorryAx", "set_option"):
            self.assertEqual(len(re.findall(rf"\b{tok}\b", txt)), 0, msg=f"forbidden token {tok}")

        added = [l[1:] for l in txt.splitlines() if l.startswith("+") and not l.startswith("+++")]
        self.assertGreaterEqual(len(added), 1290)
        for idx, line in enumerate(added):
            if re.match(r"^\s*(?:theorem|lemma|example)\b", line):
                prev = added[idx - 1].strip() if idx > 0 else ""
                self.assertTrue(
                    prev.startswith("@[category ") and "AMS 5 51" in prev,
                    msg=f"missing category/AMS attribute before line {idx + 1}: {line}",
                )

        if FC_REPO.is_dir():
            ups = subprocess.check_output(
                ["git", "-C", str(FC_REPO), "show", "upstream/main:FormalConjectures/ErdosProblems/210.lean"]
            )
            with tempfile.TemporaryDirectory() as td:
                tdp = pathlib.Path(td)
                subprocess.run(["git", "init", "-q"], cwd=td, check=True)
                f210 = tdp / "FormalConjectures" / "ErdosProblems" / "210.lean"
                f210.parent.mkdir(parents=True)
                f210.write_bytes(ups)
                chk = subprocess.run(
                    ["git", "apply", "--check", str(PATCH_CLEAN)],
                    cwd=td,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(chk.returncode, 0, msg=chk.stderr)

    def test_legacy_saat17_patch_defect_regression_detected(self) -> None:
        if PATCH_OLD.is_file():
            old_txt = PATCH_OLD.read_text(encoding="utf-8")
            self.assertEqual(sum(1 for c in old_txt if ord(c) == 36), 8)
            self.assertEqual(len(re.findall(r"\bsorry\b", old_txt)), 3)

    def test_verified_lean_module_hygiene(self) -> None:
        self.assertTrue(LEAN_VERIFIED.is_file())
        txt = LEAN_VERIFIED.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), txt)
        for tok in ("decide", "native_decide", "sorry", "admit", "axiom", "sorryAx", "set_option"):
            self.assertEqual(len(re.findall(rf"\b{tok}\b", txt)), 0, msg=f"forbidden token {tok}")
        self.assertIsNone(re.search(r"^\s*#(?:eval|print|reduce)\b", txt, re.M))
        self.assertIn("theorem erdos_210.variants.mod_four_one_upper_bound", txt)
        self.assertIn("theorem erdos_210.variants.mod4_eq1_upper_bound", txt)
        self.assertIn("theorem eventually_mod_four_one_exact", txt)

    def test_exact_cyclotomic_and_q2_centered_boroczky_witnesses(self) -> None:
        rep1 = mod.verify_centered_boroczky(1)
        self.assertEqual((rep1.n, rep1.ordinary_line_count), (5, 4))
        for k in range(2, 9):
            rep = mod.verify_centered_boroczky(k)
            self.assertEqual(rep.n, 4 * k + 1)
            self.assertEqual(rep.ordinary_line_count, 3 * k)
            self.assertEqual(rep.tangent_ordinary_count, 2 * k)
            self.assertEqual(rep.center_ray_ordinary_count, k)
            self.assertTrue(rep.satisfies_upper_bound)
        self.assertEqual(mod.count_ordinary_lines_q2(mod.rational_q2_witness(1)), 4)
        self.assertEqual(mod.count_ordinary_lines_q2(mod.rational_q2_witness(2)), 6)

    def test_kapi_json_trust0_and_standard_axioms(self) -> None:
        if not KAPI_JSON.is_file():
            return
        data = json.loads(KAPI_JSON.read_text(encoding="utf-8"))
        self.assertEqual(data.get("hukum"), "GECTI")
        self.assertEqual(data.get("durum"), "KABUL_GERCEK_TRUST0")
        self.assertEqual(data.get("ortam"), "formal_conjectures_v433")
        aks = data.get("aksiyomlar", {})
        self.assertGreaterEqual(len(aks), 60)
        for thm, ax_list in aks.items():
            self.assertTrue(set(ax_list).issubset(ALLOWED_AXIOMS), msg=f"{thm}: {ax_list}")

    def test_zero_chr36_in_test_file(self) -> None:
        self.assertNotIn(chr(36), pathlib.Path(__file__).read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
