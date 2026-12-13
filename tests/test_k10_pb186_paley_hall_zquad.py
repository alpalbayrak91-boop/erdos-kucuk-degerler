"""Unit and Hygiene Tests for k10_pb186_paley_hall_zquad_verifier.

Python -O compliant: zero ast.Assert nodes, zero chr(36) symbols.
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import k10_pb186_paley_hall_zquad_verifier as mod


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


class TestK10Pb186PaleyHallZquad(unittest.TestCase):
    def test_01_ast_and_kural3_hygiene(self) -> None:
        targets = [
            TOOLS_DIR / "k10_pb186_paley_hall_zquad_verifier.py",
            Path(__file__).resolve(),
        ]
        for path in targets:
            raw = path.read_bytes()
            check(36 not in raw, f"Forbidden currency byte found in {path.name}")
            tree = ast.parse(raw.decode("utf-8"), filename=str(path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            check(len(assert_nodes) == 0, f"ast.Assert found in {path.name}: {len(assert_nodes)}")

    def test_02_part_a_bijection_and_2d_dft(self) -> None:
        summary = mod.verify_small_primes_bijection()
        check(summary[5]["dp_bracelets"] == 6 and summary[5]["d6p_lifted_bracelets"] == 6, "p=5 bijection failed")
        check(summary[7]["dp_bracelets"] == 16 and summary[7]["d6p_lifted_bracelets"] == 16, "p=7 bijection failed")
        check(summary[11]["dp_bracelets"] == 124 and summary[11]["distinct_icv"] == 124, "p=11 bijection failed")
        check(summary[13]["dp_bracelets"] == 378 and summary[13]["distinct_icv"] == 372, "p=13 ICV count failed")
        err13 = mod.verify_2d_dft_tensor_identity([0, 1, 4, 6], 13)
        check(err13 < 1e-11, "2D DFT tensor check failed on (13,4,1) Singer set")

    def test_03_part_b1_nonfree_action_on_p13_p17(self) -> None:
        res = mod.verify_p13_p17_nonfree_orbits()
        check(res[13]["a_p"] == 6 and res[13]["orbit_hist"] == {1: 2, 2: 2}, "p=13 non-free decomposition failed")
        check(res[17]["a_p"] == 184 and res[17]["orbit_hist"] == {4: 2, 8: 22}, "p=17 non-free decomposition failed")

    def test_04_186_edo_zquad_and_singer_zquintuple(self) -> None:
        out = mod.verify_186_edo_paley_hall_and_singer()
        check(out["phi186_degree"] == 60, "Phi_186 degree mismatch")
        check(out["paley_G31_bracelet_orbit_size"] == 1, "Paley G_31 orbit size must be 1")
        check(out["hall_G31_bracelet_orbit_size"] == 3, "Hall G_31 orbit size must be 3")
        check(out["zquad_G31_orbit_size"] == 1, "Z-quadruple G_31 orbit size must be 1")
        check(out["zquad_G31_stabilizer_order"] == 15, "Z-quadruple stabilizer order must be 15")
        s_paley = out["S186_k46"]["S186_Paley"]
        s_rot = sorted((x + 37) % 186 for x in s_paley)
        s_ref = sorted((186 - x + 19) % 186 for x in s_paley)
        check(mod.dihedral_equiv(s_paley, s_rot, 186), "Rotation must be D_186-equivalent")
        check(mod.dihedral_equiv(s_paley, s_ref, 186), "Reflection must be D_186-equivalent")

    def test_05_adversarial_mutations_fail_closed(self) -> None:
        phi186 = mod.cyclotomic_poly(186)
        fam = mod.build_paley_hall_31()
        s_paley = mod.lift_hex_split(fam["J_Paley"], 31)
        perturbed = list(s_paley)
        for cand in range(186):
            if cand not in perturbed:
                perturbed[0] = cand
                break
        perturbed.sort()
        check(any(mod.set_poly_mod_phi(perturbed, phi186)), "Perturbed set must fail Phi_186 vanishing")
        with_2gon = sorted(set(s_paley) | {0, 93})
        check(not mod.polygon_free(with_2gon, 186, (2, 3, 31)), "Antipodal pair must fail polygon_free")
        with_3gon = sorted(set(s_paley) | {0, 62, 124})
        check(not mod.polygon_free(with_3gon, 186, (2, 3, 31)), "3-gon must fail polygon_free")


if __name__ == "__main__":
    unittest.main()
