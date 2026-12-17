#!/usr/bin/env python3
"""Pytest / Unittest giris noktasi: Erdos #136 DALGA-E136-121707-alchengtan dogrulama paketi."""
import importlib.util
from pathlib import Path
import unittest

_HEDEF = Path(__file__).resolve().parents[1] / "dalga" / "e136" / "dogrula_dalga_e136_alchengtan_20261217.py"
_SPEC = importlib.util.spec_from_file_location("dogrula_dalga_e136_alchengtan_20261217", _HEDEF)
_MOD = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_MOD)

TestDalgaE136Alchengtan20261217 = _MOD.TestDalgaE136Alchengtan20261217

if __name__ == "__main__":
    unittest.main()
