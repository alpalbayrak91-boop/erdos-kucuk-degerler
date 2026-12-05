import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent
if (ROOT / "erdos21_v17_n4_10_1840_orbits_cert.py").exists():
    sys.path.insert(0, str(ROOT))
else:
    sys.path.insert(0, str(ROOT.parent / "tools"))

import erdos21_v17_n4_10_1840_orbits_cert as cert


class TestErdos21V17N4Ten1840OrbitsCert(unittest.TestCase):
    def test_single_orbit_lean_semantics(self):
        cm3 = [0, 0, 37, 34, 32, 25, 19, 16, 14, 12, 0, 0]
        tr = cert.build_reftree_17_1_6_10(tuple(cm3))
        s = cert.fmt_tree(tr)
        self.assertTrue(cert.check_orbit_entry_10(cm3, s))

    def test_emit_lean_parts_deterministic(self):
        cm3 = [0, 0, 37, 34, 32, 25, 19, 16, 14, 12, 0, 0]
        tr = cert.build_reftree_17_1_6_10(tuple(cm3))
        s = cert.fmt_tree(tr)
        with tempfile.TemporaryDirectory() as td:
            written = cert.emit_lean_parts([(cm3, s)], pathlib.Path(td))
            self.assertEqual(len(written), 1)
            fname, cnt, nbytes, sha = written[0]
            self.assertEqual(cnt, 1)
            self.assertGreater(nbytes, 1000)
            self.assertEqual(len(sha), 64)
            text = fname.read_text(encoding="utf-8")
            self.assertIn("theorem orbitsPart01_len : orbitsPart01.length = 1 := rfl", text)
            self.assertIn("theorem orbitsPart01_refuted : allList orbitsPart01 checkOrbitEntry10 = true := rfl", text)
            body = text.split("-/\n", 1)[1]
            self.assertNotIn("sorry", body)
            self.assertNotIn("native_decide", body)


if __name__ == "__main__":
    unittest.main()
