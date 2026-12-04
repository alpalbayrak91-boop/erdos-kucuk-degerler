import unittest
from tools.verify_erdos214_juhasz12 import verify_all


class TestErdos214Juhasz12(unittest.TestCase):
    def test_exact_and_grid_cover(self):
        res = verify_all()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["num_points"], 12)
        self.assertLess(res["grid_worst_d2"], 0.25)


if __name__ == "__main__":
    unittest.main()
