import json
import math
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
CERT_PATH = ROOT / "data" / "erdos272_twostar_n7_10_no_counterexample.json"
LEAN_PATH = ROOT / "formal" / "Erdos272TwoStarBosluk2.lean"
DOC_PATH = ROOT / "docs" / "erdos272_twostar_eylem62571_proof_note.md"


def is_ap_mask(m: int) -> bool:
    if m == 0:
        return False
    if (m & (m - 1)) == 0:
        return True
    m2 = m & (m - 1)
    if (m2 & (m2 - 1)) == 0:
        return True
    b0 = (m & -m).bit_length() - 1
    m_rem = m ^ (1 << b0)
    b1 = (m_rem & -m_rem).bit_length() - 1
    d = b1 - b0
    prev = b1
    m_rem ^= 1 << b1
    while m_rem:
        b = (m_rem & -m_rem).bit_length() - 1
        if b - prev != d:
            return False
        prev = b
        m_rem ^= 1 << b
    return True


def mask_to_list(m: int, N: int):
    return [i + 1 for i in range(N) if (m >> i) & 1]


def is_spanned_in_A(a: int, b: int, w: int, A_set: set) -> bool:
    g = math.gcd(abs(b - a), abs(w - a))
    mn = min(a, b, w)
    mx = max(a, b, w)
    for d in range(1, g + 1):
        if g % d != 0:
            continue
        if all(x in A_set for x in range(mn, mx + 1, d)):
            return True
    return False


class TestErdos272TwoStarEylem62571(unittest.TestCase):
    def test_certificate_exists_and_valid(self):
        self.assertTrue(CERT_PATH.exists(), f"Missing {CERT_PATH}")
        data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["task_id"], "EYLEM-62571")
        self.assertEqual(data["verdict"], "NO_COUNTEREXAMPLE_IN_N_7_TO_10")
        expected_pairs = {"7": 12, "8": 16, "9": 20, "10": 25}
        for n_str, p_cnt in expected_pairs.items():
            entry = data["cpsat_n7_to_n10"][n_str]
            N = int(n_str)
            self.assertEqual(entry["C_N_2_plus_1"], math.comb(N, 2) + 1)
            self.assertEqual(entry["counterexample_target_ge"], math.comb(N, 2) + 2)
            self.assertEqual(entry["symmetry_pairs"], p_cnt)
            self.assertEqual(entry["exact_bb_proved_infeasible"], p_cnt)
            self.assertFalse(entry["exact_bb"]["counterexample"])

    def test_bosluk1_bruteforce_n3_to_n6(self):
        expected_cab = {3: 0, 4: 0, 5: 2, 6: 3}
        expected_cstar = {3: 0, 4: 0, 5: 1, 6: 1}
        for N in range(3, 7):
            ap_table = [is_ap_mask(m) for m in range(1 << N)]
            max_cab = 0
            max_cstar = 0
            for a in range(1, N + 1):
                for b in range(a + 1, N + 1):
                    bab = (1 << (a - 1)) | (1 << (b - 1))
                    G_ab = {2 * a - b, 2 * b - a}
                    if (a + b) % 2 == 0:
                        G_ab.add((a + b) // 2)
                    crooked = []
                    cstar = []
                    for m in range(1, 1 << N):
                        if (m & bab) == bab and m.bit_count() >= 4 and not ap_table[m]:
                            crooked.append(m)
                            A_set = set(mask_to_list(m, N))
                            if all(
                                is_spanned_in_A(a, b, w, A_set)
                                for w in A_set
                                if w != a and w != b and w not in G_ab
                            ):
                                cstar.append(m)

                    def max_clique(verts):
                        nV = len(verts)
                        if nV == 0:
                            return 0
                        adj = [0] * nV
                        for i in range(nV):
                            for j in range(i + 1, nV):
                                if ap_table[verts[i] & verts[j]]:
                                    adj[i] |= 1 << j
                                    adj[j] |= 1 << i
                        best = [0]

                        def rec(sz, P):
                            if sz > best[0]:
                                best[0] = sz
                            if sz + P.bit_count() <= best[0]:
                                return
                            rem = P
                            while rem:
                                if sz + P.bit_count() <= best[0]:
                                    return
                                vb = rem & -rem
                                v = vb.bit_length() - 1
                                rem ^= vb
                                P ^= vb
                                rec(sz + 1, P & adj[v])

                        rec(0, (1 << nV) - 1)
                        return best[0]

                    max_cab = max(max_cab, max_clique(crooked))
                    max_cstar = max(max_cstar, max_clique(cstar))
            self.assertEqual(max_cab, expected_cab[N])
            self.assertEqual(max_cstar, expected_cstar[N])

    def test_lean_and_doc_hygiene(self):
        self.assertTrue(LEAN_PATH.exists(), f"Missing {LEAN_PATH}")
        self.assertTrue(DOC_PATH.exists(), f"Missing {DOC_PATH}")
        lean_txt = LEAN_PATH.read_text(encoding="utf-8")
        doc_txt = DOC_PATH.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_txt)
        self.assertNotIn(chr(36), lean_txt)
        self.assertNotIn(chr(36), doc_txt)
        self.assertIn("active_lines_le_missing", lean_txt)
        self.assertIn("bosluk2_single_avoider_strict_bound", lean_txt)


if __name__ == "__main__":
    unittest.main()
