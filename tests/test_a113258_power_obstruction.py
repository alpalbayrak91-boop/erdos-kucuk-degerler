"""Repo-level unit tests for OEIS A113258 power obstruction Lean 4 & Python verifier."""
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
MOD_DIR = ROOT / "konu3" / "a113258_power_obstruction"
if str(MOD_DIR) not in sys.path:
    sys.path.insert(0, str(MOD_DIR))

from test_a113258_verifier import TestA113258PowerObstruction  # noqa: E402, F401

if __name__ == "__main__":
    unittest.main()
