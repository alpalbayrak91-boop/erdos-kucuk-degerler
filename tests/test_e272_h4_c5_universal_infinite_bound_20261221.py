import json
import re
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "formal" / "Erdos272H4C5UniversalInfiniteBound20261221.lean"
JSON_FILE = REPO_ROOT / "results" / "e272_h4_c5_threshold_n23_24_25_20261221.json"
CPP_FILE = REPO_ROOT / "tools" / "e272_h4_c5_threshold_scan.cpp"

BASE_C = [5, 7, 11, 17, 19]
BASE_Z28 = [
    [1, 7, 13, 19],
    [1, 7, 13, 19, 25],
    [5, 7, 9, 11, 13],
    [5, 7, 9, 11, 13, 15],
    [5, 7, 9, 11, 13, 15, 17],
    [5, 7, 9, 11, 13, 15, 17, 19],
    [5, 7, 9, 11, 13, 15, 17, 19, 21],
    [5, 9, 13, 17],
    [5, 9, 13, 17, 21],
    [7, 9, 11, 13],
    [7, 9, 11, 13, 15],
    [7, 9, 11, 13, 15, 17],
    [7, 9, 11, 13, 15, 17, 19],
    [7, 9, 11, 13, 15, 17, 19, 21],
    [7, 10, 13, 16],
    [7, 10, 13, 16, 19],
    [7, 13, 19, 25],
    [9, 11, 13, 15],
    [9, 11, 13, 15, 17],
    [9, 11, 13, 15, 17, 19],
    [9, 11, 13, 15, 17, 19, 21],
    [9, 13, 17, 21],
    [10, 13, 16, 19],
    [11, 13, 15, 17],
    [11, 13, 15, 17, 19],
    [11, 13, 15, 17, 19, 21],
    [13, 15, 17, 19],
    [13, 15, 17, 19, 21],
]
BASE_KILLED15 = [
    [1, 13, 19],
    [5, 13, 15],
    [7, 9, 13],
    [7, 13, 15],
    [7, 13, 16],
    [7, 13, 21],
    [7, 13, 25],
    [9, 13, 15],
    [9, 13, 19],
    [9, 13, 21],
    [10, 13, 19],
    [11, 13, 21],
    [13, 15, 19],
    [13, 15, 21],
    [13, 19, 21],
]


def is_nonempty_ap(s):
    if not s:
        return False
    if len(s) <= 2:
        return True
    arr = sorted(s)
    d = arr[1] - arr[0]
    return all(arr[i + 1] - arr[i] == d for i in range(len(arr) - 1))


def build_shifted_family(n, z):
    k = z - 13
    c_set = {x + k for x in BASE_C}
    q_set = frozenset(x for x in range(1, n + 1) if x != z and x not in c_set)
    z28 = [frozenset(x + k for x in s) for s in BASE_Z28]
    k15 = {frozenset(x + k for x in s) for s in BASE_KILLED15}
    x_sets = [frozenset((z, q)) for q in sorted(q_set)]
    pts = [x for x in range(1, n + 1) if x != z]
    y_sets = []
    for i, a in enumerate(pts):
        for b in pts[i + 1:]:
            if a in c_set and b in c_set:
                continue
            tr = frozenset((z, a, b))
            if tr in k15:
                continue
            y_sets.append(tr)
    return [q_set] + x_sets + y_sets + z28


class TestErdos272H4C5UniversalInfiniteBound(unittest.TestCase):
    def test_lean_file_hygiene_and_master_theorem(self):
        self.assertTrue(LEAN_FILE.exists(), f"Missing {LEAN_FILE}")
        text = LEAN_FILE.read_text(encoding="utf-8")
        self.assertIn("theorem universal_h4_c5_infinite_bound", text)
        self.assertIn("theorem universal_h4_c5_size_formula", text)
        self.assertIn("theorem universal_z28_inter_q_ap", text)
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        for line in code_only.splitlines():
            stripped = line.split("--", 1)[0].strip()
            self.assertNotIn("sorry", stripped)
            self.assertNotIn("native_decide", stripped)
            self.assertFalse(stripped.startswith("axiom "))

    def test_cpp_threshold_scanner_present(self):
        self.assertTrue(CPP_FILE.exists(), f"Missing {CPP_FILE}")
        text = CPP_FILE.read_text(encoding="utf-8")
        self.assertIn("int solve_one(uint32_t C_bm)", text)
        self.assertIn("reflect_mask", text)

    def test_threshold_json_invariants(self):
        self.assertTrue(JSON_FILE.exists(), f"Missing {JSON_FILE}")
        data = json.loads(JSON_FILE.read_text(encoding="utf-8"))
        scans = {row["N"]: row for row in data["exhaustive_central_threshold_scans"]}
        self.assertEqual(scans[23]["max_F"], 251)
        self.assertEqual(scans[23]["diff_from_choose2"], -2)
        self.assertEqual(scans[24]["max_F"], 274)
        self.assertEqual(scans[24]["diff_from_choose2"], -2)
        self.assertEqual(scans[25]["max_F"], 299)
        self.assertEqual(scans[25]["diff_from_choose2"], -1)
        self.assertEqual(scans[25]["unique_max_representative"], [5, 7, 11, 17, 19])
        self.assertEqual(data["negative_c6_extension_at_N25_z13"]["best_F"], 296)

    def test_brute_force_shifted_family_validity(self):
        for n, z in [(25, 13), (26, 13), (26, 14), (27, 14), (33, 17)]:
            fam = build_shifted_family(n, z)
            self.assertEqual(len(set(fam)), len(fam))
            self.assertEqual(len(fam), n * (n - 1) // 2 - 1)
            for i in range(len(fam)):
                si = fam[i]
                for j in range(i + 1, len(fam)):
                    self.assertTrue(is_nonempty_ap(si & fam[j]))


if __name__ == "__main__":
    unittest.main()
