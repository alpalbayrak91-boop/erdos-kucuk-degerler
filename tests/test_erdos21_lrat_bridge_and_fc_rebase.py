import hashlib
import itertools
import re
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
BRIDGE_PATH = REPO_ROOT / 'formal' / 'Erdos21V17N4NineLratBridge.lean'

EXPECTED_BRIDGE_SHA256 = '0f19a07710f5867db27c64a09f59821fba43aa7c1fa76cd083dae76d150b6783'
EXPECTED_BRIDGE_BYTES = 306813

UPSTREAM_IS_EL_DEF = (
    'def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=\n'
    '  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧\n'
    '    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A'
)

UPSTREAM_F_DEF = (
    'noncomputable def f (n : ℕ) : ℕ :=\n'
    '  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}'
)

F4_WITNESS = [
    [0, 1, 2, 3], [0, 4, 5, 6], [1, 4, 7, 8], [2, 5, 7, 9], [3, 6, 8, 9],
    [0, 7, 8, 10], [1, 5, 6, 10], [2, 3, 4, 10], [0, 1, 4, 9],
]

F5_WITNESS = [
    [0, 1, 2, 3, 4], [0, 1, 5, 6, 7], [0, 2, 8, 9, 10], [0, 5, 8, 11, 12],
    [2, 5, 13, 14, 15], [3, 6, 8, 13, 16], [4, 5, 9, 10, 13], [2, 4, 6, 11, 12],
    [4, 7, 8, 14, 16], [3, 7, 9, 11, 15], [1, 10, 12, 15, 16], [1, 6, 9, 11, 14],
    [3, 7, 10, 12, 14],
]


def is_erdos_lovasz_family_py(n: int, family: list[list[int]]) -> bool:
    sets = [frozenset(edge) for edge in family]
    if len(set(sets)) != len(family):
        return False
    if any(len(edge) != n for edge in sets):
        return False
    for i, a in enumerate(sets):
        for b in sets[i:]:
            if not (a & b):
                return False
    universe = sorted(set().union(*sets))
    for r in range(n):
        for subset in itertools.combinations(universe, r):
            s_set = frozenset(subset)
            if not any(s_set.isdisjoint(edge) for edge in sets):
                return False
    return True


def scan_clause(falsified: set[int], clause: list[int]) -> tuple[str, int | None]:
    unit_lit: int | None = None
    for lit in clause:
        if -lit in falsified:
            return ('satisfied', None)
        if lit in falsified:
            continue
        if unit_lit is None:
            unit_lit = lit
        else:
            return ('nonUnit', None)
    if unit_lit is None:
        return ('conflict', None)
    return ('unit', unit_lit)


def check_rup_step(db: dict[int, list[int]], clause: list[int], hints: list[int]) -> bool:
    if any(-lit in clause for lit in clause):
        return True
    falsified = set(clause)
    for cid in hints:
        if cid not in db:
            return False
        status, unit_lit = scan_clause(falsified, db[cid])
        if status == 'conflict':
            return True
        if status == 'unit':
            assert unit_lit is not None
            falsified.add(-unit_lit)
        else:
            return False
    return False


def check_rup_lrat_unsat(cnf: list[tuple[int, list[int]]], steps: list[tuple]) -> bool:
    db = {cid: list(cl) for cid, cl in cnf}
    for step in steps:
        kind = step[0]
        if kind == 'del':
            for cid in step[1]:
                db.pop(cid, None)
        elif kind == 'add':
            _, new_id, clause, hints = step
            if not check_rup_step(db, clause, hints):
                return False
            if len(clause) == 0:
                return True
            db[new_id] = list(clause)
        else:
            return False
    return False


class TestErdos21LratBridgeAndCrossToolchain(unittest.TestCase):
    def setUp(self) -> None:
        self.raw = BRIDGE_PATH.read_bytes()
        self.text = self.raw.decode('utf-8')

    def test_file_integrity_and_zero_chr36(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_BRIDGE_BYTES)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_BRIDGE_SHA256)
        self.assertNotIn(36, self.raw)

    def test_zero_sorry_zero_native_decide_and_cross_toolchain_portability(self) -> None:
        code_lines = []
        in_block = False
        for line in self.text.splitlines():
            s = line.strip()
            if in_block:
                if '-/' in s:
                    in_block = False
                continue
            if s.startswith('/-'):
                if '-/' not in s[2:]:
                    in_block = True
                continue
            code_lines.append(line.split('--')[0])
        stripped = '\n'.join(code_lines)
        self.assertIsNone(re.search(r'\bsorry\b', stripped))
        self.assertIsNone(re.search(r'\badmit\b', stripped))
        self.assertIsNone(re.search(r'\bnative_decide\b', stripped))
        self.assertIsNone(re.search(r'^\s*axiom\s+', stripped, flags=re.MULTILINE))
        self.assertNotIn('Finset.ne_empty_iff_nonempty', stripped)
        self.assertNotIn('Finset.nonempty_iff_ne_empty', stripped)
        self.assertIn('eq_empty_or_nonempty', stripped)

    def test_upstream_21_lean_signature_parity_and_bridge_theorems(self) -> None:
        self.assertIn(UPSTREAM_IS_EL_DEF, self.text)
        self.assertIn(UPSTREAM_F_DEF, self.text)
        for required in (
            'theorem f_one : f 1 = 1',
            'theorem f_two : f 2 = 3',
            'theorem f_three : f 3 = 6',
            'theorem f_four : f 4 = 9',
            'theorem card_twelve_five_n4_ge_five',
            'theorem card_twelve_five_mantel_slope_four_bound',
            'theorem card_twelve_five_v18_n4_bounds',
            'theorem card_twelve_five_v19_n4_ne_five',
            'theorem card_twelve_five_v19_n4_ne_nine',
            'theorem card_twelve_five_v19_n4_bounds',
            'theorem rupCheckSoundness',
            'structure V17N4Nine1113LratCertificate',
            'theorem card_twelve_five_v17_n4_nine_impossible_of_1113_lrat',
            'theorem erdos21_f5_eq_13_conditional_on_1113_lrat',
        ):
            self.assertIn(required, self.text)

    def test_finite_witness_families_f4_eq_9_and_f5_le_13(self) -> None:
        self.assertEqual(len(F4_WITNESS), 9)
        self.assertTrue(is_erdos_lovasz_family_py(4, F4_WITNESS))
        self.assertEqual(len(F5_WITNESS), 13)
        self.assertTrue(is_erdos_lovasz_family_py(5, F5_WITNESS))

    def test_rup_lrat_reference_kernel_accepts_valid_and_rejects_invalid(self) -> None:
        unsat_cnf = [
            (1, [1, 2]),
            (2, [-1, 2]),
            (3, [1, -2]),
            (4, [-1, -2]),
        ]
        valid_cert = [
            ('add', 5, [2], [1, 2]),
            ('del', [1, 2]),
            ('add', 6, [], [5, 3, 4]),
        ]
        self.assertTrue(check_rup_lrat_unsat(unsat_cnf, valid_cert))

        sat_cnf = [(1, [1, 2]), (2, [-1, 2]), (3, [1, -2])]
        bogus_cert = [('add', 4, [], [1, 2, 3])]
        self.assertFalse(check_rup_lrat_unsat(sat_cnf, bogus_cert))


if __name__ == '__main__':
    unittest.main()
