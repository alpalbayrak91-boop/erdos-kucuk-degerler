from __future__ import annotations

import ast
import copy
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_zar14x20_w134_n8eq3_p4_orb16_complete_20261225 as mod  # noqa: E402


class TestP4Orb16CompleteVerifier(unittest.TestCase):
    def test_ast_no_assert_no_float(self) -> None:
        src = (TOOLS_DIR / "verify_zar14x20_w134_n8eq3_p4_orb16_complete_20261225.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        float_calls = [
            n for n in ast.walk(tree)
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
        ]
        self.assertEqual(asserts, [])
        self.assertEqual(float_calls, [])

    def test_full_hash_dag_and_77_accounting(self) -> None:
        res = mod.verify_p4_orb16_complete(REPO_ROOT, run_all=False)
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_P4_ORB16_COMPLETE_OK")
        self.assertTrue(res["p4_orb16_complete"])
        self.assertFalse(res["n8eq3_complete"])
        self.assertEqual(res["stages_verified"], 7)
        self.assertEqual(res["files_sha256_verified"], 13)
        self.assertEqual(res["t5461_closed_total"], 77)

    def test_tampered_sha_fail_closed(self) -> None:
        tampered = copy.deepcopy(list(mod.STAGES))
        tampered[0]["script_sha256"] = "0" * 64
        with self.assertRaises(mod.VerificationError):
            mod.verify_p4_orb16_complete(REPO_ROOT, stages=tuple(tampered), run_all=False)

    def test_dag_cycle_fail_closed(self) -> None:
        cyclic = copy.deepcopy(list(mod.STAGES))
        cyclic[0]["depends_on"] = (cyclic[-1]["id"],)
        with self.assertRaises(mod.VerificationError):
            mod.validate_stage_dag(tuple(cyclic))


if __name__ == "__main__":
    unittest.main()
