"""Independent pure-stdlib verifier for teorth/equational_theories Issue #1533.

Equations:
- E13102: x = y * ((z * (x * (x * z))) * y)
- E33273 (dual): x = (y * (((z * x) * x) * z)) * y
"""

import itertools
import json
import random
import time
from typing import Dict, List, Optional, Sequence, Tuple

Table = Sequence[Sequence[int]]


def flip_table(table: Table) -> List[List[int]]:
    """Return the opposite (transposed) magma table: op'(x, y) = op(y, x)."""
    n = len(table)
    return [[table[j][i] for j in range(n)] for i in range(n)]


def satisfies_e13102(table: Table) -> bool:
    """Check E13102: x = y * ((z * (x * (x * z))) * y) for all x, y, z."""
    n = len(table)
    for x in range(n):
        row_x = table[x]
        for z in range(n):
            xz = row_x[z]
            xxz = row_x[xz]
            w = table[z][xxz]
            row_w = table[w]
            for y in range(n):
                if table[y][row_w[y]] != x:
                    return False
    return True


def satisfies_e33273(table: Table) -> bool:
    """Check dual E33273: x = (y * (((z * x) * x) * z)) * y for all x, y, z."""
    n = len(table)
    for x in range(n):
        for z in range(n):
            zx = table[z][x]
            zxx = table[zx][x]
            w = table[zxx][z]
            for y in range(n):
                if table[table[y][w]][y] != x:
                    return False
    return True


def first_counterexample_e13102(table: Table) -> Optional[Tuple[int, int, int, int]]:
    """Return first (x, y, z, rhs) violating E13102, or None if satisfied."""
    n = len(table)
    for x in range(n):
        for y in range(n):
            for z in range(n):
                rhs = table[y][table[table[z][table[x][table[x][z]]]][y]]
                if rhs != x:
                    return (x, y, z, rhs)
    return None


def first_counterexample_e33273(table: Table) -> Optional[Tuple[int, int, int, int]]:
    """Return first (x, y, z, rhs) violating E33273, or None if satisfied."""
    n = len(table)
    for x in range(n):
        for y in range(n):
            for z in range(n):
                rhs = table[table[y][table[table[table[z][x]][x]][z]]][y]
                if rhs != x:
                    return (x, y, z, rhs)
    return None


def is_left_surjective(table: Table) -> bool:
    """Return True iff every row L_y is a permutation of range(n)."""
    n = len(table)
    expected = set(range(n))
    return all(len(row) == n and set(row) == expected for row in table)


def is_latin_square(table: Table) -> bool:
    """Return True iff table is a Latin square (quasigroup)."""
    n = len(table)
    expected = set(range(n))
    if not all(len(row) == n and set(row) == expected for row in table):
        return False
    return all({table[r][c] for r in range(n)} == expected for c in range(n))


def scan_all_magmas(n: int) -> Dict[str, int]:
    """Exhaustively scan all n^(n^2) magmas of order n for E13102 and E33273."""
    total = 0
    e13102_models = 0
    e33273_models = 0
    duality_mismatches = 0
    for flat in itertools.product(range(n), repeat=n * n):
        table = [list(flat[i * n : (i + 1) * n]) for i in range(n)]
        total += 1
        ok_13102 = satisfies_e13102(table)
        ok_33273 = satisfies_e33273(table)
        if ok_13102:
            e13102_models += 1
        if ok_33273:
            e33273_models += 1
        if satisfies_e13102(flip_table(table)) != ok_33273:
            duality_mismatches += 1
    return {
        "order": n,
        "total_magmas": total,
        "e13102_models": e13102_models,
        "e33273_models": e33273_models,
        "duality_mismatches": duality_mismatches,
    }


def scan_n3_left_surjective() -> Dict[str, int]:
    """Exhaustively scan all (3!)^3 = 216 left-surjective magmas of order 3."""
    perms = list(itertools.permutations(range(3)))
    total = 0
    latin_count = 0
    e13102_models = 0
    e33273_models_on_left_surj = 0
    e33273_models_on_right_surj = 0
    for r0, r1, r2 in itertools.product(perms, repeat=3):
        table = [list(r0), list(r1), list(r2)]
        total += 1
        if is_latin_square(table):
            latin_count += 1
        if satisfies_e13102(table):
            e13102_models += 1
        if satisfies_e33273(table):
            e33273_models_on_left_surj += 1
        if satisfies_e33273(flip_table(table)):
            e33273_models_on_right_surj += 1
    return {
        "order": 3,
        "left_surjective_checked": total,
        "latin_squares_subset": latin_count,
        "e13102_models": e13102_models,
        "e33273_models_on_left_surj": e33273_models_on_left_surj,
        "e33273_models_on_right_surj": e33273_models_on_right_surj,
    }


def generate_latin_squares(n: int) -> List[List[List[int]]]:
    """Generate all n x n Latin squares via column-bitmask backtracking."""
    perms = list(itertools.permutations(range(n)))
    results: List[List[List[int]]] = []
    col_used = [0] * n
    current: List[List[int]] = []

    def backtrack(row_idx: int) -> None:
        if row_idx == n:
            results.append([row[:] for row in current])
            return
        for p in perms:
            conflict = False
            for c, val in enumerate(p):
                if col_used[c] & (1 << val):
                    conflict = True
                    break
            if conflict:
                continue
            for c, val in enumerate(p):
                col_used[c] |= 1 << val
            current.append(list(p))
            backtrack(row_idx + 1)
            current.pop()
            for c, val in enumerate(p):
                col_used[c] ^= 1 << val

    backtrack(0)
    return results


def scan_n4_latin_and_left_surjective(
    left_surjective_sample_size: int = 500, seed: int = 1533
) -> Dict[str, int]:
    """Exhaustively scan all 576 4x4 Latin squares + random left-surjective sample."""
    latin_squares = generate_latin_squares(4)
    e13102_latin_models = 0
    e33273_latin_models = 0
    for sq in latin_squares:
        if satisfies_e13102(sq):
            e13102_latin_models += 1
        if satisfies_e33273(sq):
            e33273_latin_models += 1

    rng = random.Random(seed)
    perms4 = [list(p) for p in itertools.permutations(range(4))]
    e13102_left_surj_models = 0
    e33273_left_surj_models = 0
    for _ in range(left_surjective_sample_size):
        table = [rng.choice(perms4)[:] for _ in range(4)]
        if satisfies_e13102(table):
            e13102_left_surj_models += 1
        if satisfies_e33273(table):
            e33273_left_surj_models += 1

    return {
        "order": 4,
        "latin_squares_exhaustive_checked": len(latin_squares),
        "e13102_latin_models": e13102_latin_models,
        "e33273_latin_models": e33273_latin_models,
        "left_surjective_sample_checked": left_surjective_sample_size,
        "e13102_left_surj_models": e13102_left_surj_models,
        "e33273_left_surj_models": e33273_left_surj_models,
    }


def _random_latin_square(n: int, rng: random.Random) -> List[List[int]]:
    """Generate a random n x n Latin square via randomized backtracking."""
    col_used = [0] * n
    rows: List[List[int]] = []

    def fill_row(r: int, c: int, row: List[int], row_mask: int) -> bool:
        if c == n:
            rows.append(row[:])
            if r + 1 == n:
                return True
            if fill_row(r + 1, 0, [], 0):
                return True
            rows.pop()
            return False
        used = row_mask | col_used[c]
        cands = [v for v in range(n) if not (used & (1 << v))]
        rng.shuffle(cands)
        for v in cands:
            bit = 1 << v
            col_used[c] |= bit
            row.append(v)
            if fill_row(r, c + 1, row, row_mask | bit):
                return True
            row.pop()
            col_used[c] ^= bit
        return False

    fill_row(0, 0, [], 0)
    return rows


def scan_n5_latin_sample(random_sample_size: int = 1000, seed: int = 1533) -> Dict[str, int]:
    """Scan structured 5x5 Latin squares (isotopes of Z/5Z and non-cyclic loop) + random sample."""
    base_cyclic = [[(i + j) % 5 for j in range(5)] for i in range(5)]
    base_non_cyclic = [
        [0, 1, 2, 3, 4],
        [1, 0, 3, 4, 2],
        [2, 3, 4, 1, 0],
        [3, 4, 0, 2, 1],
        [4, 2, 1, 0, 3],
    ]
    assert is_latin_square(base_cyclic)
    assert is_latin_square(base_non_cyclic)

    structured_checked = 0
    e13102_models = 0
    e33273_models = 0

    for base in (base_cyclic, base_non_cyclic):
        for row_perm in itertools.permutations(range(5)):
            sq = [base[r][:] for r in row_perm]
            structured_checked += 1
            if satisfies_e13102(sq):
                e13102_models += 1
            if satisfies_e33273(sq):
                e33273_models += 1

    rng = random.Random(seed)
    random_checked = 0
    for _ in range(random_sample_size):
        sq = _random_latin_square(5, rng)
        random_checked += 1
        if satisfies_e13102(sq):
            e13102_models += 1
        if satisfies_e33273(sq):
            e33273_models += 1

    return {
        "order": 5,
        "structured_latin_checked": structured_checked,
        "random_latin_checked": random_checked,
        "total_latin_checked": structured_checked + random_checked,
        "e13102_models": e13102_models,
        "e33273_models": e33273_models,
    }


def linear_magma_table(m: int, a: int, b: int, c: int) -> List[List[int]]:
    """Build Cayley table for op(x, y) = (a*x + b*y + c) mod m."""
    return [[(a * x + b * y + c) % m for y in range(m)] for x in range(m)]


def scan_linear_magmas(m_min: int = 2, m_max: int = 17) -> Dict[str, object]:
    """Exhaustively scan op(x, y) = (a*x + b*y + c) mod m for m in [m_min, m_max]."""
    total_triples = 0
    total_e13102_models = 0
    total_e33273_models = 0
    per_modulus: List[Dict[str, int]] = []

    for m in range(m_min, m_max + 1):
        triples_m = 0
        pass_c1 = 0
        pass_c2 = 0
        pass_c3 = 0
        pass_c1_c2 = 0
        pass_c2_c3 = 0
        pass_c1_c2_c3 = 0
        e13102_m = 0
        e33273_m = 0

        for a in range(m):
            for b in range(m):
                c1 = (a * a * b * b * (1 + b)) % m == 1
                c2 = (a + b * b) % m == 0
                c3 = (a * b * (a + b * b * b)) % m == 0
                for c in range(m):
                    triples_m += 1
                    if c1:
                        pass_c1 += 1
                    if c2:
                        pass_c2 += 1
                    if c3:
                        pass_c3 += 1
                    if c1 and c2:
                        pass_c1_c2 += 1
                    if c2 and c3:
                        pass_c2_c3 += 1
                    if c1 and c2 and c3:
                        pass_c1_c2_c3 += 1
                    table = linear_magma_table(m, a, b, c)
                    if satisfies_e13102(table):
                        e13102_m += 1
                    if satisfies_e33273(table):
                        e33273_m += 1

        total_triples += triples_m
        total_e13102_models += e13102_m
        total_e33273_models += e33273_m
        per_modulus.append(
            {
                "m": m,
                "triples": triples_m,
                "pass_c1": pass_c1,
                "pass_c2": pass_c2,
                "pass_c3": pass_c3,
                "pass_c1_c2": pass_c1_c2,
                "pass_c2_c3": pass_c2_c3,
                "pass_c1_c2_c3": pass_c1_c2_c3,
                "e13102_models": e13102_m,
                "e33273_models": e33273_m,
            }
        )

    return {
        "m_range": [m_min, m_max],
        "total_triples_checked": total_triples,
        "total_e13102_models": total_e13102_models,
        "total_e33273_models": total_e33273_models,
        "contradiction": (
            "(C1) a^2*b^2*(1+b)=1 (mod m) implies a,b are units; "
            "(C2) a+b^2=0 and (C3) a*b*(a+b^3)=0 imply b=1 and a=-1 (mod m); "
            "substituting into (C1) gives 2=1 (mod m), impossible for all m>=2."
        ),
        "per_modulus": per_modulus,
    }


def verify_duality_suite(random_count: int = 500, seed: int = 1533) -> Dict[str, int]:
    """Verify satisfies_e13102(flip_table(T)) == satisfies_e33273(T) systematically and randomly."""
    checked = 0
    mismatches = 0

    def check_table(t: Table) -> None:
        nonlocal checked, mismatches
        checked += 1
        ft = flip_table(t)
        if satisfies_e13102(ft) != satisfies_e33273(t):
            mismatches += 1
        if satisfies_e33273(ft) != satisfies_e13102(t):
            mismatches += 1

    for n in (1, 2):
        for flat in itertools.product(range(n), repeat=n * n):
            check_table([list(flat[i * n : (i + 1) * n]) for i in range(n)])

    perms3 = list(itertools.permutations(range(3)))
    for r0, r1, r2 in itertools.product(perms3, repeat=3):
        check_table([list(r0), list(r1), list(r2)])

    rng = random.Random(seed)
    for i in range(random_count):
        n = 2 + (i % 5)
        t = [[rng.randrange(n) for _ in range(n)] for _ in range(n)]
        check_table(t)

    return {"tables_checked": checked, "mismatches": mismatches}


def run_full_verification() -> Dict[str, object]:
    t0 = time.perf_counter()
    report = {
        "issue": "teorth/equational_theories#1533",
        "equations": {
            "E13102": "x = y * ((z * (x * (x * z))) * y)",
            "E33273": "x = (y * (((z * x) * x) * z)) * y",
        },
        "n1_exhaustive": scan_all_magmas(1),
        "n2_exhaustive": scan_all_magmas(2),
        "n3_left_surjective_exhaustive": scan_n3_left_surjective(),
        "n4_latin_and_left_surjective": scan_n4_latin_and_left_surjective(),
        "n5_latin_sample": scan_n5_latin_sample(),
        "linear_magmas_m2_to_17": scan_linear_magmas(2, 17),
        "duality_suite": verify_duality_suite(),
    }
    report["elapsed_seconds"] = round(time.perf_counter() - t0, 4)
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_verification(), indent=2))
