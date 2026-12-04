import json
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_PATH = ROOT / "data" / "erdos272_twostar_bosluk1_n25_and_n13_cert.json"
LEAN_PATH = ROOT / "formal" / "Erdos272TwoStarBosluk3aCollapseAndRefutation.lean"


def is_ap(elems) -> bool:
    pts = sorted(elems)
    if len(pts) == 0:
        return False
    if len(pts) <= 2:
        return True
    d = pts[1] - pts[0]
    return all(pts[i] - pts[i - 1] == d for i in range(2, len(pts)))


class TestErdos272TwoStarBosluk3aStratEdfb(unittest.TestCase):
    def test_01_lean_hygiene(self) -> None:
        self.assertTrue(LEAN_PATH.is_file(), f"Missing {LEAN_PATH}")
        text = LEAN_PATH.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), text)
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        self.assertNotRegex(code_only, r"\bsorry\b")
        self.assertNotRegex(code_only, r"\bnative_decide\b")
        self.assertNotRegex(code_only, r"^\s*axiom\b", msg=str(LEAN_PATH))

    def test_02_bosluk1_n19_to_n25_witnesses_from_def(self) -> None:
        data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
        b1 = data["bosluk1_exact_max_C_star_N4_to_N25"]
        self.assertEqual(len(b1["N"]), 22)
        self.assertEqual(len(b1["values"]), 22)
        self.assertEqual(
            b1["values"],
            [0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 6, 6, 6, 8, 8, 8, 8, 8, 8, 10],
        )
        for n_str, entry in b1["new_exact_N19_to_N25"].items():
            N = int(n_str)
            a, b = entry["pair"]
            D = b - a
            self.assertEqual(D, entry["D"])
            sets = entry["sets"]
            self.assertEqual(len(sets), entry["size"])
            G = {2 * a - b, 2 * b - a}
            if (a + b) % 2 == 0:
                G.add((a + b) // 2)
            for A in sets:
                As = set(A)
                self.assertIn(a, As)
                self.assertIn(b, As)
                self.assertGreaterEqual(len(As), 4)
                self.assertFalse(is_ap(As))
                self.assertTrue(all(1 <= x <= N for x in As))
                for w in As - ({a, b} | G):
                    spanned = False
                    for d in range(1, D + 1):
                        if D % d == 0 and (w - a) % d == 0:
                            lo = min(a, b, w)
                            hi = max(a, b, w)
                            if all(x in As for x in range(lo, hi + 1, d)):
                                spanned = True
                                break
                    self.assertTrue(spanned, f"N={N} w={w} not spanned in {A}")
            for i in range(len(sets)):
                for j in range(i + 1, len(sets)):
                    self.assertTrue(is_ap(set(sets[i]) & set(sets[j])))

    def test_03_bosluk3a_standalone_refutations_N10_N14(self) -> None:
        for N, x, y, expected_sz in [(10, 1, 6, 38), (14, 1, 8, 80)]:
            Q = tuple(i for i in range(1, N + 1) if i != x)
            aps = set()
            for d in range(1, N):
                left = []
                v = y - d
                while v >= 1 and v != x:
                    left.append(v)
                    v -= d
                left.reverse()
                right = []
                v = y + d
                while v <= N and v != x:
                    right.append(v)
                    v += d
                full = left + [y] + right
                yi = len(left)
                for i in range(yi + 1):
                    for j in range(yi, len(full)):
                        if j - i + 1 >= 2:
                            aps.add(tuple(full[i : j + 1]))
            self.assertIn(Q, aps)
            self.assertEqual(len(aps), expected_sz)
            m_y = N - 2
            q_pairs = m_y * (m_y - 1) // 2
            self.assertGreater(len(aps), 1 + m_y + q_pairs)
            aps_list = [set(s) for s in aps]
            for i in range(len(aps_list)):
                for j in range(i + 1, len(aps_list)):
                    self.assertTrue(is_ap(aps_list[i] & aps_list[j]))

    def test_04_bosluk3a_small_my_d_eq_1_collapse(self) -> None:
        for N in range(6, 21):
            for a in range(1, N + 1):
                for d in range(2, N):
                    for k in range(2, N):
                        if a + (k - 1) * d <= N:
                            m_B = (N - 1) - k
                            self.assertGreater(2 * m_B + 4, N)

    def test_05_global_twostar_cert_table_integrity(self) -> None:
        data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
        rows = data["global_twostar_exact_bbmc_N7_to_N13"]
        self.assertEqual([r["N"] for r in rows], [7, 8, 9, 10, 11, 12, 13])
        for r in rows:
            N = r["N"]
            self.assertEqual(r["C_N_2_plus_1"], N * (N - 1) // 2 + 1)
            self.assertEqual(r["target_ge"], N * (N - 1) // 2 + 2)
            self.assertEqual(r["counterexamples"], 0)


if __name__ == "__main__":
    unittest.main()
