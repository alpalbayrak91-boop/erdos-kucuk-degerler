"""Unittest & adversarial tamper-test suite for Zarankiewicz z(14, 20; 3, 3) w=134
n_8 = 3 closures of P4 ORB3[8], P4 ORB3[2], and P3 ORB3[16] (FLEX-202612150740-FDEFA9).

Runs cleanly under `python3 -O -m unittest` in both standalone GitHub Actions CI (`tests/`)
and workspace `zarankiewicz/`, with stdlib only, zero byte-36, and zero ast.Assert.
"""

from __future__ import annotations

import ast
import copy
import json
import lzma
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if (HERE.parent / "tools" / "verify_zar14x20_w134_n8eq3_p3orb16_p4orb28_20261221.py").is_file():
    REPO_ROOT = HERE.parent
    TOOLS_DIR = REPO_ROOT / "tools"
    DATA_DIR = REPO_ROOT / "data"
    FORMAL_DIR = REPO_ROOT / "formal"
    BUNDLE_PATH = (DATA_DIR / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz.b64") if (DATA_DIR / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz.b64").is_file() else (DATA_DIR / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz")
else:
    TOOLS_DIR = HERE
    DATA_DIR = HERE
    FORMAL_DIR = HERE
    BUNDLE_PATH = HERE / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_zar14x20_w134_n8eq3_p3orb16_p4orb28_20261221 as vmod  # noqa: E402


class TestZar14x20W134N8Eq3P3Orb16P4Orb28(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.xz_bytes = vmod.load_xz_or_b64_bytes(BUNDLE_PATH)
        cls.bundle_dict = json.loads(lzma.decompress(cls.xz_bytes).decode("utf-8"))
        cls.result = vmod.verify_bundle_bytes(cls.xz_bytes)

    def test_end_to_end_verification_and_accounting(self) -> None:
        r = self.result
        self.assertEqual(r["status"], "ZAR14X20_W134_N8EQ3_P3ORB16_P4ORB28_VERIFIED_OK")
        self.assertEqual(
            r["closed_pairs"],
            [["8:3,7:8,6:9", 8], ["8:3,7:8,6:9", 2], ["8:3,7:9,6:7,5:1", 16]],
        )
        self.assertEqual(r["open_n8eq3_pairs_before"], 6)
        self.assertEqual(r["open_n8eq3_pairs_after"], 3)
        self.assertEqual(
            r["remaining_open_n8eq3_pairs"],
            [["8:3,7:9,6:7,5:1", 3], ["8:3,7:8,6:9", 3], ["8:3,7:8,6:9", 16]],
        )
        self.assertEqual(r["total_pure_rup_lrat_proofs_verified"], 2)
        self.assertEqual(r["total_pure_rup_lrat_add_steps"], 304)
        self.assertEqual(r["RAT"], 0)
        self.assertTrue(r["derived_empty"])
        self.assertGreater(r["total_farkas_certs_verified"], 500)
        self.assertEqual(r["stats"]["t5461_branches_closed"], 11)

    def test_adversarial_tamper_p4_orb8_wave1_farkas_rejected(self) -> None:
        bad = copy.deepcopy(self.bundle_dict)
        w1 = bad["closures"]["P4_ORB8"]["wave1_5col_kills"]
        first_r4 = next(iter(w1.keys()))
        fc = w1[first_r4]["final_cert"]
        self.assertEqual(fc["kind"], "FARKAS")
        fc["y_eq"]["7"] = int(fc["y_eq"]["7"]) + 10_000_000
        with self.assertRaises(vmod.VerificationError):
            vmod.verify_bundle_dict(bad)

    def test_adversarial_tamper_p4_orb2_missing_orbit_rejected(self) -> None:
        bad = copy.deepcopy(self.bundle_dict)
        j0 = bad["closures"]["P4_ORB2"]["joint_iter5_waves"][0]["killed"]
        first_r4 = next(iter(j0.keys()))
        del j0[first_r4]
        with self.assertRaises(vmod.VerificationError):
            vmod.verify_bundle_dict(bad)

    def test_adversarial_tamper_p3_orb16_lrat_hint_rejected(self) -> None:
        bad = copy.deepcopy(self.bundle_dict)
        lrat = bad["embedded_orb16_pure_rup_lrat"]["fano_orb16_core32_p2_max4_pure_rup_lrat"]
        lines = lrat["lrat_txt"].splitlines()
        for idx, line in enumerate(lines):
            toks = line.split()
            if len(toks) >= 4 and toks[1] != "d":
                toks[-2] = "-1"
                lines[idx] = " ".join(toks)
                break
        lrat["lrat_txt"] = "\n".join(lines)
        with self.assertRaises(vmod.VerificationError):
            vmod.verify_bundle_dict(bad)

    def test_adversarial_tamper_p3_orb16_t5461_branch_missing_rejected(self) -> None:
        bad = copy.deepcopy(self.bundle_dict)
        bad["closures"]["P3_ORB16"]["t5461_branches"].pop()
        with self.assertRaises(vmod.VerificationError):
            vmod.verify_bundle_dict(bad)

    def test_hygiene_zero_byte36_zero_assert_zero_float_verifier_and_lean(self) -> None:
        verifier_fp = TOOLS_DIR / "verify_zar14x20_w134_n8eq3_p3orb16_p4orb28_20261221.py"
        gen_fp = TOOLS_DIR / "generate_zar14x20_w134_n8eq3_p3orb16_p4orb28_20261221.py"
        lean_fp = FORMAL_DIR / "Zar14x20W134N8Eq3P3Orb16P4Orb28Soundness20261221.lean"
        test_fp = Path(__file__).resolve()

        home_marker = b"/" + b"home" + b"/" + b"alp"
        for fp in (verifier_fp, gen_fp, lean_fp, test_fp):
            self.assertTrue(fp.is_file(), f"Missing deliverable file: {fp.name}")
            raw = fp.read_bytes()
            self.assertEqual(raw.count(36), 0, f"Unexpected byte 36 in {fp.name}")
            self.assertNotIn(home_marker, raw, f"Hardcoded host path in {fp.name}")

        for py_fp in (verifier_fp, gen_fp, test_fp):
            tree = ast.parse(py_fp.read_text(encoding="utf-8"))
            self.assertFalse(
                any(isinstance(n, ast.Assert) for n in ast.walk(tree)),
                f"ast.Assert found in {py_fp.name}",
            )

        v_tree = ast.parse(verifier_fp.read_text(encoding="utf-8"))
        self.assertFalse(
            any(isinstance(n, ast.Constant) and isinstance(n.value, float) for n in ast.walk(v_tree)),
            "Float literal found in zero-float verifier",
        )
        stdlib = set(sys.stdlib_module_names)
        for node in ast.walk(v_tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertIn(alias.name.split(".")[0], stdlib)
            elif isinstance(node, ast.ImportFrom) and node.module:
                self.assertIn(node.module.split(".")[0], stdlib)

        lean_txt = lean_fp.read_text(encoding="utf-8")
        for banned in ("sor" + "ry", "ad" + "mit", "native_" + "decide", "axi" + "om "):
            self.assertNotIn(banned, lean_txt, f"Banned token found in {lean_fp.name}")


if __name__ == "__main__":
    unittest.main()
