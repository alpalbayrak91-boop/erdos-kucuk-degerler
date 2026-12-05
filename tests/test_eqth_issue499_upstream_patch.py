import pathlib
import subprocess
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "formal" / "EquationalTheoriesIssue499UpstreamPatch.lean"
PATCH_DOC = ROOT / "dis_katki" / "eqth_issue499_upstream_pr_and_comment_20261205.md"

EXPECTED_THEOREMS = [
    "ETP499UpstreamPatch.liftOnList_of_decidableEq",
    "ETP499UpstreamPatch.FreeMagmaWithLaws.isModel_of_decidableEq",
    "ETP499UpstreamPatch.Completeness'_of_decidableEq",
    "ETP499UpstreamPatch.Completeness_of_decidableEq",
    "ETP499UpstreamPatch.FreeMagmaWithLaws.evalHom_map_op_choiceFree",
    "ETP499UpstreamPatch.Quot_liftEq_choiceFree",
]


class TestEqThIssue499UpstreamPatch(unittest.TestCase):
    def test_files_exist_and_zero_dollar_sign(self):
        for path in (LEAN_FILE, PATCH_DOC):
            self.assertTrue(path.exists(), f"Missing {path}")
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden ASCII 36 found in {path}")

    def test_lean_compile_and_zero_choice_axioms(self):
        proc = subprocess.run(
            ["lean", "--trust=0", "-DwarningAsError=true", str(LEAN_FILE)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"Lean failed: {proc.stderr}")
        out = proc.stdout
        for thm in EXPECTED_THEOREMS:
            self.assertIn(f"'{thm}'", out)
        self.assertNotIn("Classical.choice", out)
        self.assertNotIn("sorryAx", out)
        self.assertNotIn("Lean.ofReduceBool", out)


if __name__ == "__main__":
    unittest.main()
