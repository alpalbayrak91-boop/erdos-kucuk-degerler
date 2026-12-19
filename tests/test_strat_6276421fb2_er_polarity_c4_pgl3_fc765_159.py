import unittest
from pathlib import Path

from tools.verify_strat_6276421fb2_er_polarity import (
    audit_lean_files,
    build_er_graph,
    check_c4_free_and_invariants,
    exact_alpha_branch_and_bound,
    gf4_add,
    gf4_mul,
    gf8_add,
    gf8_mul,
    gf9_add,
    gf9_mul,
    gf11_add,
    gf11_mul,
    run_all_checks,
    verify_pgl3_11_symmetry,
)


class TestStrat6276421fb2ErPolarity(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.repo_root = Path(__file__).resolve().parent.parent

    def test_full_verification_pipeline(self) -> None:
        res = run_all_checks(self.repo_root)
        self.assertEqual(res["status"], "OK")
        self.assertEqual(res["exact_alpha_er4"], 7)
        self.assertEqual(res["pgl3_11_symmetry"]["orbit_V1"], 66)
        self.assertEqual(res["pgl3_11_symmetry"]["residual_after_v0"], 120)

    def test_er_c4_free_invariants(self) -> None:
        for q, add, mul, exp_v, exp_e in [
            (4, gf4_add, gf4_mul, 21, 50),
            (8, gf8_add, gf8_mul, 73, 324),
            (9, gf9_add, gf9_mul, 91, 450),
            (11, gf11_add, gf11_mul, 133, 792),
        ]:
            pts, adj = build_er_graph(q, add, mul)
            inv = check_c4_free_and_invariants(q, pts, adj, add, mul)
            self.assertEqual(inv["vertices"], exp_v)
            self.assertEqual(inv["edges"], exp_e)

    def test_er4_exact_alpha(self) -> None:
        _, adj4 = build_er_graph(4, gf4_add, gf4_mul)
        self.assertEqual(exact_alpha_branch_and_bound(adj4), 7)

    def test_pgl3_11_orbits(self) -> None:
        pts11, adj11 = build_er_graph(11, gf11_add, gf11_mul)
        sym = verify_pgl3_11_symmetry(pts11, adj11)
        self.assertEqual(sym["W"], 12)
        self.assertEqual(sym["V1"], 66)
        self.assertEqual(sym["V2"], 55)
        self.assertEqual(sym["orbit_V1"], 66)
        self.assertEqual(sym["closed_nbhd_v0"], 13)
        self.assertEqual(sym["residual_after_v0"], 120)

    def test_lean_files_audit(self) -> None:
        hashes = audit_lean_files(self.repo_root)
        self.assertEqual(len(hashes), 5)


if __name__ == "__main__":
    unittest.main()
