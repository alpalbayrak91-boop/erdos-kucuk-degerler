import json
import unittest
from pathlib import Path

from tools.erdos770_q1mod8_sieve_verify import verify_report

REPO = Path(__file__).resolve().parents[1]
DATA_JSON = REPO / "data" / "erdos770_q1mod8_full_sieve_STRAT-BD5047C3C9.json"
NOTEBOOK = REPO / "notebooks" / "colab_erdos770_q1mod8_sieve_STRAT-BD5047C3C9.ipynb"


class TestErdos770Q1Mod8SieveStratBD5047C3C9(unittest.TestCase):
    def test_full_sieve_report_integrity_and_orders(self) -> None:
        res = verify_report(DATA_JSON)
        self.assertEqual(res["status"], "VERIFIED")
        self.assertEqual(res["total_gt5m"], 132275220)
        self.assertEqual(res["candidates_verified"], 68)
        self.assertEqual(res["r7_count"], 57)
        self.assertEqual(res["r8_count"], 11)
        self.assertEqual(res["claimed_terms_verified"], 20)

    def test_chebotarev_density_consistency(self) -> None:
        data = json.loads(DATA_JSON.read_text(encoding="utf-8"))
        total = data["sieve_summary"]["total_eliminated_primes_gt5m"]
        fail_p2 = data["fail_hist_gt5m"]["r=0_fail_p=2"]
        # Theoretical density for 2^m != 1 mod q (q == 1 mod 8) is 5/6 = 0.833333...
        self.assertAlmostEqual(fail_p2 / total, 5.0 / 6.0, places=4)

    def test_colab_metadata_and_notebook_valid(self) -> None:
        data = json.loads(DATA_JSON.read_text(encoding="utf-8"))
        colab = data["colab_oturum"]
        self.assertTrue(colab["session_terminated"])
        self.assertEqual(colab["cu_used"], 0.0)
        nb = json.loads(NOTEBOOK.read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 3)


if __name__ == "__main__":
    unittest.main()
