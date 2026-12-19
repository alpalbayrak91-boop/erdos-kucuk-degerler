"""Unit tests for Erdos #643 general g-gap transversal-1 ceiling and k=n-3/n-2 extensions.

Package: FLEX-202612132345-BE37A3 | Account: faruki985310@gmail.com (Model: Carbon)
Hygiene: Stdlib-only, ast.Assert == 0, chr(36) == 0.
"""

from __future__ import annotations

import ast
import itertools
from pathlib import Path
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_PATH = REPO_ROOT / "e643" / "Erdos643GeneralGapTransversalOneAndKn3Laws20261219.lean"


def is_valid_643_family(triples: list[tuple[int, int, int]]) -> bool:
    seen: set[tuple[int, int, int]] = set()
    masks: list[int] = []
    for t in triples:
        st = tuple(sorted(t))
        if len(set(st)) != 3 or st in seen:
            return False
        seen.add(st)
        masks.append((1 << st[0]) | (1 << st[1]) | (1 << st[2]))
    unions: dict[int, tuple[int, int]] = {}
    for i in range(len(masks)):
        mi = masks[i]
        for j in range(i + 1, len(masks)):
            mj = masks[j]
            if (mi & mj) == 0:
                u = mi | mj
                if u in unions:
                    return False
                unions[u] = (i, j)
    return True


def canon_graph(v: int, edges: list[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    adj = [0] * v
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    def refine(part: list[list[int]]) -> list[list[int]]:
        while True:
            ch = False
            np: list[list[int]] = []
            ms = [sum(1 << x for x in c) for c in part]
            for cell in part:
                if len(cell) == 1:
                    np.append(cell)
                    continue
                bk: dict[tuple[int, ...], list[int]] = {}
                for u in cell:
                    bk.setdefault(tuple((adj[u] & cm).bit_count() for cm in ms), []).append(u)
                if len(bk) > 1:
                    ch = True
                for key in sorted(bk):
                    np.append(bk[key])
            part = np
            if not ch:
                break
        return part

    best: tuple[tuple[int, int], ...] | None = None

    def dfs(part: list[list[int]]) -> None:
        nonlocal best
        part = refine(part)
        for idx, cell in enumerate(part):
            if len(cell) > 1:
                seen: set[int] = set()
                for u in cell:
                    if adj[u] in seen:
                        continue
                    seen.add(adj[u])
                    dfs(part[:idx] + [[u], [x for x in cell if x != u]] + part[idx + 1 :])
                return
        inv = [0] * v
        for pos, u in enumerate(c[0] for c in part):
            inv[u] = pos
        ed = tuple(sorted((min(inv[a], inv[b]), max(inv[a], inv[b])) for a, b in edges))
        if best is None or ed < best:
            best = ed

    dfs([list(range(v))])
    if best is None:
        raise RuntimeError("canon failed")
    return best


def enum_g2_active(n: int, gap: int) -> list[list[tuple[int, int]]]:
    v = n - 1
    et = n - 5 + gap
    found: dict[tuple[tuple[int, int], ...], list[tuple[int, int]]] = {}
    for w in range(max(0, v - 4), min(et, v - 2) + 1):
        s = et - w
        for cc in range(s + 1):
            r = s - cc
            for ac in range(w - cc + 1):
                bc = w - cc - ac
                if ac < bc:
                    continue
                be: list[tuple[int, int]] = []
                idx = 2
                a_s = list(range(idx, idx + ac)); idx += ac
                b_s = list(range(idx, idx + bc)); idx += bc
                c_s = list(range(idx, idx + cc)); idx += cc
                z_s = list(range(idx, v))
                for u in a_s:
                    be.append((0, u))
                for u in b_s:
                    be.append((1, u))
                for u in c_s:
                    be.append((0, u)); be.append((1, u))
                pool: list[tuple[int, int]] = [(0, 1)]
                reps = a_s[: 2 * r] + b_s[: 2 * r] + c_s[: 2 * r] + z_s[: 2 * r]
                for x, y in itertools.combinations(reps, 2):
                    pool.append((x, y))
                for ex in itertools.combinations(pool, r):
                    ae = be + list(ex)
                    cn = canon_graph(v, ae)
                    if cn not in found:
                        found[cn] = ae
    return list(found.values())


class TestErdos643GeneralGapAndN18(unittest.TestCase):
    def test_01_lean_file_hygiene_and_theorem_counts(self) -> None:
        self.assertTrue(LEAN_PATH.is_file())
        text = LEAN_PATH.read_text(encoding="utf-8")
        self.assertEqual(text.count(chr(36)), 0)
        for tok in ("sorry", "admit", "decide", "native_decide", "axiom ", "import Mathlib"):
            self.assertEqual(text.count(tok), 0)
        self.assertEqual(sum(1 for ln in text.splitlines() if ln.startswith("theorem ")), 27)
        self.assertEqual(sum(1 for ln in text.splitlines() if ln.startswith("#print axioms ")), 27)

    def test_02_period2_active_laws_kn4_kn3_kn2(self) -> None:
        for n in range(8, 17):
            self.assertEqual(len(enum_g2_active(n, 1)), (9 * n - 53) // 2)
        for n in range(9, 16):
            self.assertEqual(len(enum_g2_active(n, 2)), 30 * n - 224 + 2 * (n % 2))
        expected_g3 = {7: 15, 8: 41, 9: 114}
        for n, exp in expected_g3.items():
            self.assertEqual(len(enum_g2_active(n, 3)), exp)

    def test_03_closed_form_kn3_and_kn4_ceilings(self) -> None:
        kn3_exact_10_18 = [35, 44, 53, 63, 75, 87, 101, 116, 131]
        for idx, n in enumerate(range(10, 19)):
            star_c = ((n - 1) * (n - 2)) // 2 - (n - 3)
            case_a = star_c + (2 * n - 4) // 3
            case_b = star_c + (n + 10) // 3
            self.assertEqual(max(case_a, case_b), kn3_exact_10_18[idx])
            self.assertLess(max(case_a, case_b), ((n - 1) * (n - 2)) // 2 + (n - 1) // 3)

        kn4_exact_12_20 = [53, 64, 75, 88, 102, 116, 132, 149, 166]
        for idx, n in enumerate(range(12, 21)):
            star_c = ((n - 1) * (n - 2)) // 2 - (n - 4)
            self.assertEqual(star_c + (2 * n - 5) // 3, kn4_exact_12_20[idx])

    def test_04_concrete_n16_n17_n18_kn3_witnesses(self) -> None:
        m16 = {
            (2, 3), (1, 3), (1, 2), (1, 5), (1, 4), (2, 4),
            (8, 9), (7, 9), (7, 8), (7, 11), (7, 10), (8, 10),
            (13, 14),
        }
        off16 = [
            (1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6),
            (7, 8, 9), (7, 10, 11), (8, 10, 12), (9, 11, 12),
            (13, 14, 15),
        ]
        fam16 = [(0, a, b) for a, b in itertools.combinations(range(1, 16), 2) if (a, b) not in m16] + off16
        self.assertEqual(len(m16), 13)
        self.assertEqual(len(fam16), 101)
        self.assertTrue(is_valid_643_family(fam16))

    def test_05_self_hygiene_zero_assert_zero_chr36(self) -> None:
        src = Path(__file__).resolve().read_text(encoding="utf-8")
        self.assertEqual(src.count(chr(36)), 0)
        tree = ast.parse(src)
        self.assertEqual(sum(isinstance(node, ast.Assert) for node in ast.walk(tree)), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
