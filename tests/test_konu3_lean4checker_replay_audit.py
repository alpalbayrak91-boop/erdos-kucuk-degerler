import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1] / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import konu3_lean4checker_replay_audit as audit  # noqa: E402


PROOFGATE_FORMAL = pathlib.Path(
    "/home/alp/workspace/agent-hub/projects/github/proofgate/formal"
)


class TestKonu3Lean4CheckerReplayAudit(unittest.TestCase):
    def test_probe_lean4checker_in_path_and_sha256(self) -> None:
        info = audit.probe_lean4checker()
        self.assertTrue(info["available"], "lean4checker PATH icinde bulunamadi")
        self.assertEqual(info["version_returncode"], 0)
        self.assertIn("lean4checker", info["version_output"])
        self.assertIsNotNone(info["wrapper_sha256"])
        self.assertEqual(len(info["wrapper_sha256"]), 64)
        if info["toolchain_checker_sha256"] is not None:
            self.assertEqual(len(info["toolchain_checker_sha256"]), 64)

    def test_corrupt_olean_negative_control_fails_as_expected(self) -> None:
        res = audit.run_corrupt_olean_negative_control()
        self.assertEqual(res["status"], "FAIL")
        self.assertNotEqual(res["returncode"], 0)
        self.assertTrue(res["negative_control_passed"])
        self.assertTrue(bool(res["stderr"] or res["stdout"]))

    def test_live_replay_lean4_meta_audit_if_present(self) -> None:
        olean = PROOFGATE_FORMAL / "Lean4MetaAudit.olean"
        if not olean.is_file():
            self.skipTest("Lean4MetaAudit.olean bu konakta mevcut degil")
        res = audit.replay_module("Lean4MetaAudit", [PROOFGATE_FORMAL], fresh=False)
        self.assertEqual(res["status"], "PASS", res)
        self.assertEqual(res["returncode"], 0)

    def test_missing_module_returns_fail(self) -> None:
        res = audit.replay_module("NonExistentModuleXYZ_42", [PROOFGATE_FORMAL], fresh=False)
        self.assertEqual(res["status"], "FAIL")
        self.assertNotEqual(res["returncode"], 0)


if __name__ == "__main__":
    unittest.main()
