import json
import math
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
SCAN_JSON = ROOT / "data" / "erdos272_twostar_strat553498aa25_scans.json"
LEAN_FILE = ROOT / "formal" / "Erdos272TwoStarBosluk123Sublemmas.lean"
DOC_FILE = ROOT / "docs" / "erdos272_twostar_strat553498aa25_gap_closure_note.md"


def is_sorted_ap(elems) -> bool:
    if not elems:
        return False
    if len(elems) <= 2:
        return True
    d = elems[1] - elems[0]
    if d <= 0:
        return False
    return all(elems[i] - elems[i - 1] == d for i in range(2, len(elems)))


def is_spanned_in_set(elems_set, a: int, b: int, w: int) -> bool:
    delta = b - a
    for d in range(1, delta + 1):
        if delta % d != 0 or (w - a) % d != 0:
            continue
        lo = min(a, b, w)
        hi = max(a, b, w)
        if (hi - lo) // d + 1 < 3:
            continue
        if all(t in elems_set for t in range(lo, hi + 1, d)):
            return True
    return False


def verify_cstar_witness(n: int, a: int, b: int, witness) -> None:
    g_ab = {2 * a - b, 2 * b - a}
    if (a + b) % 2 == 0:
        g_ab.add((a + b) // 2)
    norm = [tuple(sorted(set(s))) for s in witness]
    assert len(set(norm)) == len(norm), "Duplicate set in witness"
    for s in norm:
        assert len(s) >= 4 and not is_sorted_ap(s), f"Member not crooked: {s}"
        assert 1 <= s[0] and s[-1] <= n, f"Out of range: {s}"
        sset = set(s)
        assert a in sset and b in sset, f"Missing pair ({a},{b}) in {s}"
        for w in sset:
            if w not in (a, b) and w not in g_ab:
                assert is_spanned_in_set(sset, a, b, w), f"Unspanned element {w} in {s}"
    for i in range(len(norm)):
        si = set(norm[i])
        for j in range(i + 1, len(norm)):
            inter = sorted(si.intersection(norm[j]))
            assert is_sorted_ap(inter), f"Non-AP intersection for ({i},{j}): {inter}"


class TestErdos272TwoStarStrat553498AA25(unittest.TestCase):
    def test_01_bosluk1_sequence_and_n19_n25_witnesses(self) -> None:
        data = json.loads(SCAN_JSON.read_text(encoding="utf-8"))
        b1 = data["bosluk1_exact_cstar_n4_to_n25"]
        self.assertEqual(
            b1["sequence_n4_to_n25"],
            [0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 6, 6, 6, 8, 8, 8, 8, 8, 8, 10],
        )
        w19 = b1["witness_n19_pair_7_13"]
        self.assertEqual(len(w19), 8)
        verify_cstar_witness(19, 7, 13, w19)
        w25 = b1["witness_n25_pair_7_19"]
        self.assertEqual(len(w25), 10)
        verify_cstar_witness(25, 7, 19, w25)

    def test_02_bosluk2_strict_band_n13_n14_and_threshold(self) -> None:
        data = json.loads(SCAN_JSON.read_text(encoding="utf-8"))
        entries = data["bosluk2_strict_band_first_nonempty_n13_n14"]["entries"]
        self.assertEqual(len(entries), 2)
        for row in entries:
            n = row["N"]
            x = row["x"]
            eps_x = min(x - 1, n - x) // 2
            self.assertEqual(row["eps_x"], eps_x)
            self.assertLess(row["m"], eps_x)
            self.assertEqual(row["violations"], 0)
            self.assertEqual(row["exact_max_G"], math.comb(n, 2) - 1)
            self.assertEqual(row["exact_max_F"], math.comb(n, 2))
        for n in range(3, 13):
            self.assertTrue(all(min(x - 1, n - x) // 2 <= 2 for x in range(1, n + 1)))

    def test_03_bosluk3_branch3a_n5_to_n14(self) -> None:
        data = json.loads(SCAN_JSON.read_text(encoding="utf-8"))
        b3 = data["bosluk3_branch3a_exact_n5_to_n14"]
        self.assertEqual(b3["durum"], "ACIK_GENEL_N")
        entries = b3["entries"]
        self.assertEqual([e["N"] for e in entries], list(range(5, 15)))
        for row in entries:
            n = row["N"]
            self.assertEqual(row["violations"], 0)
            self.assertEqual(row["C_N_2_plus_1"], math.comb(n, 2) + 1)
            self.assertEqual(row["exact_max_F_3A"], math.comb(n, 2))

    def test_04_lean_and_doc_hygiene(self) -> None:
        lean_txt = LEAN_FILE.read_text(encoding="utf-8")
        doc_txt = DOC_FILE.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_txt)
        self.assertNotIn(chr(36), doc_txt)
        code_only = re.sub(r"/-.*?-/", "", lean_txt, flags=re.S)
        self.assertNotRegex(code_only, r"\bsorry\b")
        self.assertNotRegex(code_only, r"\bnative_decide\b")
        for thm in (
            "divisors_le_two_mul_sqrt",
            "tau_sq_le_four_mul",
            "bosluk1_cstar_linear_O_N_bound",
            "bosluk2_strict_band_nonempty_iff",
            "bosluk2_strict_band_closed",
            "bosluk3_branch3a_fy_members_are_aps",
            "bosluk3_branch3a_fx_tail_is_ap",
            "bosluk3_branch3a_kstar_reduction",
        ):
            self.assertIn(f"theorem {thm}", lean_txt)


if __name__ == "__main__":
    unittest.main()
