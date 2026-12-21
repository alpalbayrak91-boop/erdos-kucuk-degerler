import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

from bootstrap_burning_coi0_referee_and_tree_lag_20261221 import (  # noqa: E402
    A000055_N1_20,
    CIRC_15_EXPECTED_N11_30,
    CIRC_23_EXPECTED_N7_30,
    O4_EXPECTED_FREE_ORBITS_T1_4,
    O4_EXPECTED_MAX_BURNED,
    O4_EXPECTED_STRICT_ORBITS_T1_4,
    TREE_AMIN_DYN_N1_20,
    TREE_GLAG_N1_20,
    verify_circulant_sequences,
    verify_o4_invariants_and_witnesses,
    verify_tree_census_and_obstructions,
)


class TestBootstrapBurningO4CircTrees20261221(unittest.TestCase):
    def test_o4_invariants_orbits_and_all_13_witnesses(self) -> None:
        res = verify_o4_invariants_and_witnesses()
        self.assertEqual(res["simulated_witnesses"], O4_EXPECTED_MAX_BURNED)
        self.assertEqual(res["strict_orbits_t1_4"], O4_EXPECTED_STRICT_ORBITS_T1_4)
        self.assertEqual(res["free_orbits_t1_4"], O4_EXPECTED_FREE_ORBITS_T1_4)
        self.assertNotEqual(res["w1_x_count"], res["w1_fx_count"])

    def test_circulant_c23_and_c15_exact_b2(self) -> None:
        res = verify_circulant_sequences()
        self.assertEqual(res["C_n(2,3)"], CIRC_23_EXPECTED_N7_30)
        self.assertEqual(res["C_n(1,5)"], CIRC_15_EXPECTED_N11_30)
        self.assertGreater(res["C_n(1,5)"][0], res["C_n(1,5)"][1])

    def test_trees_universal_min_b2_and_parity_lag_obstructions(self) -> None:
        res = verify_tree_census_and_obstructions(12)
        self.assertEqual(res["dyn_n1_to_max"], TREE_AMIN_DYN_N1_20[:12])
        self.assertEqual(res["lag_n1_to_max"], TREE_GLAG_N1_20[:12])

    def test_saved_json_and_lean_formal_module_integrity(self) -> None:
        data_path = ROOT / "data" / "bootstrap_burning_o4_circ_trees_20261221.json"
        self.assertTrue(data_path.exists())
        payload = json.loads(data_path.read_text(encoding="utf-8"))
        self.assertEqual(
            payload["o4_referee"]["exact_max_burned_t1_13"],
            O4_EXPECTED_MAX_BURNED,
        )
        self.assertEqual(
            payload["trees_min_b2_and_lag_n1_20"]["total_unlabeled_trees_scanned"],
            sum(A000055_N1_20),
        )
        self.assertEqual(
            payload["trees_min_b2_and_lag_n1_20"]["a_min_dynamic_n1_20"],
            TREE_AMIN_DYN_N1_20,
        )
        self.assertEqual(
            payload["trees_min_b2_and_lag_n1_20"]["g_lag_static_minus_dynamic_n1_20"],
            TREE_GLAG_N1_20,
        )

        lean_path = ROOT / "formal" / "BootstrapBurningPerturbationAndTreeBounds20261221.lean"
        self.assertTrue(lean_path.exists())
        src = lean_path.read_text(encoding="utf-8")
        for required_thm in (
            "theorem stepF_insert_iff",
            "theorem w1_step_shift_disagreement",
            "theorem burn_trajectory_cone_subset",
            "theorem degree_le_one_must_be_source",
            "theorem tree_min_b2_universal_lower_bound",
            "theorem parity_lag_pigeonhole_obstructions",
        ):
            self.assertIn(required_thm, src)
        self.assertNotIn("sorry", src)
        self.assertNotIn("axiom ", src)


if __name__ == "__main__":
    unittest.main()
