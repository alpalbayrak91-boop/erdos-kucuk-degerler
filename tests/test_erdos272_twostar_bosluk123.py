import hashlib
import json
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
EVIDENCE_PATH = ROOT / "data" / "erdos272_twostar_bosluk123_evidence.json"


class TestErdos272TwoStarBosluk123(unittest.TestCase):
    def test_01_evidence_manifest_and_sha256_integrity(self) -> None:
        self.assertTrue(EVIDENCE_PATH.is_file(), f"Missing {EVIDENCE_PATH}")
        data = json.loads(EVIDENCE_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["paket_kodu"], "STRAT-1AA362A8D3")
        self.assertEqual(data["lake_build_exit_code"], 0)
        self.assertEqual(len(data["moduller"]), 3)
        for mod in data["moduller"]:
            lean_path = ROOT / mod["dosya"]
            self.assertTrue(lean_path.is_file(), f"Missing {lean_path}")
            actual_sha = hashlib.sha256(lean_path.read_bytes()).hexdigest()
            self.assertEqual(actual_sha, mod["sha256"], f"SHA mismatch for {mod['dosya']}")
            text = lean_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)
            # Strip block comments before checking for sorry / axiom / native_decide in code
            code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
            self.assertNotRegex(code_only, r"\bsorry\b")
            self.assertNotRegex(code_only, r"\bnative_decide\b")
            self.assertNotRegex(code_only, r"^\s*axiom\b", msg=mod["dosya"])

    def test_02_bosluk1_extension_set_property(self) -> None:
        for a in range(-6, 7):
            for b in range(a + 1, 8):
                g = {2 * a - b, 2 * b - a}
                if (a + b) % 2 == 0:
                    g.add((a + b) // 2)
                self.assertLessEqual(len(g), 3)
                for w in range(-15, 16):
                    if w not in g:
                        self.assertNotEqual(a + b, 2 * w)
                        self.assertNotEqual(a + w, 2 * b)
                        self.assertNotEqual(b + w, 2 * a)

    def test_03_bosluk2_punctured_window_no_3ap(self) -> None:
        for d in range(1, 20):
            w = [-2 * d, -d, d, 2 * d]
            for i in range(4):
                for j in range(i + 1, 4):
                    for k in range(j + 1, 4):
                        self.assertNotEqual(w[i] + w[k], 2 * w[j])

    def test_04_bosluk3_prefix_suffix_inequality(self) -> None:
        for p_max in range(0, 6):
            for s_max in range(0, 6):
                grid = [(p, s) for p in range(p_max + 1) for s in range(s_max + 1)]
                q_cross = [ps for ps in grid if ps[0] >= 1 and ps[1] >= 1]
                self.assertEqual(len(grid), 1 + p_max + s_max + len(q_cross))


if __name__ == "__main__":
    unittest.main()
