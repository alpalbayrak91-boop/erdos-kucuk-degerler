import unittest
from unittest.mock import patch

from tools.kissat_solver_probe import locate_solver, probe_binary


class TestKissatSolverProbe(unittest.TestCase):
    def test_locate_solver_prefers_kissat(self) -> None:
        name, path = locate_solver("kissat")
        self.assertEqual(name, "kissat")
        self.assertIsNotNone(path)

    def test_kissat_live_sat_and_unsat(self) -> None:
        name, path = locate_solver("kissat")
        self.assertEqual(name, "kissat")
        assert path is not None
        res = probe_binary("kissat", path)
        self.assertTrue(res["ok"], res)
        self.assertEqual(res["sat_rc"], 10)
        self.assertEqual(res["unsat_rc"], 20)
        self.assertEqual(len(res["sha256"]), 64)

    def test_cadical_fallback_when_kissat_missing(self) -> None:
        real_which = __import__("shutil").which

        def fake_which(cmd: str) -> str | None:
            if cmd == "kissat":
                return None
            return real_which(cmd)

        with patch("shutil.which", side_effect=fake_which), patch("os.path.isfile", return_value=False):
            name, path = locate_solver("kissat")
            self.assertEqual(name, "cadical")
            self.assertIsNotNone(path)


if __name__ == "__main__":
    unittest.main()
