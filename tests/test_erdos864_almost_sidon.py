import subprocess
import sys
import unittest
from pathlib import Path


class TestErdos864AlmostSidon(unittest.TestCase):
    def test_verify_erdos864_script(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        script = repo_root / "erdos864_almost_sidon" / "verify_erdos864.py"
        self.assertTrue(script.is_file(), f"Missing verifier script: {script}")
        proc = subprocess.run(
            [sys.executable, str(script)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
        self.assertIn("OK: all Erdős #864 witnesses", proc.stdout)


if __name__ == "__main__":
    unittest.main()
