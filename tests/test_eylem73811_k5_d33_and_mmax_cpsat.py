import json
import unittest
from pathlib import Path

from tools.eylem73811_mmax_cpsat_scanner_and_verifier import (
    verify_forcing_witness,
    verify_json_file,
)


REPO_ROOT = Path(__file__).resolve().parents[1]
DATA_JSON = REPO_ROOT / "data" / "eylem73811_mmax_d17_64_cpsat_witnesses.json"
LEAN_FILE = REPO_ROOT / "formal" / "SidonModEmbeddingK5UpperBound33.lean"
TEX_FILE = REPO_ROOT / "docs" / "eylem73811_k5_d36_analytical_proof.tex"
NB_FILE = REPO_ROOT / "notebooks" / "colab_eylem73811_sidon_mmax_cpsat.ipynb"


class TestEylem73811K5D33AndMmaxCpsat(unittest.TestCase):
    def test_all_witnesses_d17_to_64_verified(self) -> None:
        self.assertTrue(DATA_JSON.exists(), f"Missing {DATA_JSON}")
        ok, count, msg = verify_json_file(DATA_JSON)
        self.assertTrue(ok, msg)
        self.assertEqual(count, 48)
        payload = json.loads(DATA_JSON.read_text(encoding="utf-8"))
        self.assertEqual(payload["range_D"], [17, 64])
        self.assertTrue(payload["all_equal_2D_plus_1"])
        ds = [row["D"] for row in payload["witnesses"]]
        self.assertEqual(ds, list(range(17, 65)))

    def test_known_k5_d22_witnesses_and_non_forcing(self) -> None:
        ok1, _ = verify_forcing_witness(22, [0, 1, 14, 19, 22])
        ok2, _ = verify_forcing_witness(22, [0, 3, 8, 21, 22])
        self.assertTrue(ok1)
        self.assertTrue(ok2)
        ok_bad, _ = verify_forcing_witness(36, [0, 1, 4, 10, 36])
        self.assertFalse(ok_bad)

    def test_proof_and_notebook_artifacts_present(self) -> None:
        self.assertTrue(LEAN_FILE.exists())
        lean_src = LEAN_FILE.read_text(encoding="utf-8")
        self.assertIn("T_main_k5_dmax_le_33", lean_src)
        self.assertIn("T_cor_k5_no_forcing_ge_36", lean_src)
        self.assertNotIn("sorry", lean_src.split("namespace AlpLab.SidonK5UpperBound33", 1)[1])
        self.assertTrue(TEX_FILE.exists())
        self.assertTrue(NB_FILE.exists())


if __name__ == "__main__":
    unittest.main()
