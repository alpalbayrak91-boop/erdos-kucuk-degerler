"""Independent finite-magma and duality verifier for teorth/equational_theories PR #1536.

Covers the four order-5 Austin-law dual pairs:
  (21714, 24200), (21864, 24199), (21865, 24197), (21866, 24201).
"""

from __future__ import annotations

import hashlib
import itertools
import json
import random
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

Table = Tuple[Tuple[int, ...], ...]

DUAL_PAIRS: Tuple[Tuple[int, int], ...] = (
    (21714, 24200),
    (21864, 24199),
    (21865, 24197),
    (21866, 24201),
)


def op_rev(table: Table) -> Table:
    """Return opposite magma table: (op_rev M)[x][y] = M[y][x]."""
    n = len(table)
    return tuple(tuple(table[y][x] for y in range(n)) for x in range(n))


def right_projection_magma(n: int) -> Table:
    """Return right-projection magma of order n: op(a, b) = b."""
    return tuple(tuple(b for b in range(n)) for _ in range(n))


def eval_eq_21714(t: Table, x: int, y: int, z: int) -> bool:
    """x = (y ◇ (y ◇ x)) ◇ (x ◇ (x ◇ z))"""
    return x == t[t[y][t[y][x]]][t[x][t[x][z]]]


def eval_eq_24200(t: Table, x: int, y: int, z: int) -> bool:
    """x = ((y ◇ x) ◇ x) ◇ ((x ◇ z) ◇ z)"""
    return x == t[t[t[y][x]][x]][t[t[x][z]][z]]


def eval_eq_21864(t: Table, x: int, y: int, z: int) -> bool:
    """x = (y ◇ (z ◇ x)) ◇ (x ◇ (x ◇ y))"""
    return x == t[t[y][t[z][x]]][t[x][t[x][y]]]


def eval_eq_24199(t: Table, x: int, y: int, z: int) -> bool:
    """x = ((y ◇ x) ◇ x) ◇ ((x ◇ z) ◇ y)"""
    return x == t[t[t[y][x]][x]][t[t[x][z]][y]]


def eval_eq_21865(t: Table, x: int, y: int, z: int) -> bool:
    """x = (y ◇ (z ◇ x)) ◇ (x ◇ (x ◇ z))"""
    return x == t[t[y][t[z][x]]][t[x][t[x][z]]]


def eval_eq_24197(t: Table, x: int, y: int, z: int) -> bool:
    """x = ((y ◇ x) ◇ x) ◇ ((x ◇ y) ◇ z)"""
    return x == t[t[t[y][x]][x]][t[t[x][y]][z]]


def eval_eq_21866(t: Table, x: int, y: int, z: int, w: int) -> bool:
    """x = (y ◇ (z ◇ x)) ◇ (x ◇ (x ◇ w))"""
    return x == t[t[y][t[z][x]]][t[x][t[x][w]]]


def eval_eq_24201(t: Table, x: int, y: int, z: int, w: int) -> bool:
    """x = ((y ◇ x) ◇ x) ◇ ((x ◇ z) ◇ w)"""
    return x == t[t[t[y][x]][x]][t[t[x][z]][w]]


EQUATION_SPECS: Dict[int, Tuple[int, Callable[..., bool]]] = {
    21714: (3, eval_eq_21714),
    24200: (3, eval_eq_24200),
    21864: (3, eval_eq_21864),
    24199: (3, eval_eq_24199),
    21865: (3, eval_eq_21865),
    24197: (3, eval_eq_24197),
    21866: (4, eval_eq_21866),
    24201: (4, eval_eq_24201),
}


def satisfies_equation(table: Table, eq_id: int) -> bool:
    """Return True iff magma `table` satisfies equation `eq_id` universally."""
    n = len(table)
    arity, fn = EQUATION_SPECS[eq_id]
    for args in itertools.product(range(n), repeat=arity):
        if not fn(table, *args):
            return False
    return True


def pair_map(table: Table, a: int, b: int) -> Tuple[int, int]:
    """F(a, b) = (a ◇ (a ◇ b), b ◇ (b ◇ a))."""
    return (table[a][table[a][b]], table[b][table[b][a]])


def pair_inv(table: Table, u: int, v: int) -> Tuple[int, int]:
    """G(u, v) = (v ◇ u, u ◇ v)."""
    return (table[v][u], table[u][v])


def pair_map_has_left_inverse(table: Table) -> bool:
    """Return True iff G(F(a, b)) = (a, b) for all a, b in magma."""
    n = len(table)
    for a in range(n):
        for b in range(n):
            u, v = pair_map(table, a, b)
            if pair_inv(table, u, v) != (a, b):
                return False
    return True


def all_magmas(n: int) -> List[Table]:
    """Enumerate all n^(n^2) magmas of order n (intended for n <= 2)."""
    result: List[Table] = []
    for flat in itertools.product(range(n), repeat=n * n):
        table = tuple(tuple(flat[i * n : (i + 1) * n]) for i in range(n))
        result.append(table)
    return result


def sample_magmas(n: int, count: int, seed: int = 20261205) -> List[Table]:
    """Generate `count` deterministic pseudo-random magmas of order n."""
    rng = random.Random(seed)
    result: List[Table] = []
    for _ in range(count):
        table = tuple(tuple(rng.randrange(n) for _ in range(n)) for _ in range(n))
        result.append(table)
    return result


def verify_pointwise_duality(table: Table) -> bool:
    """Verify pointwise equivalence of all 4 dual pairs between `table` and `op_rev(table)`."""
    n = len(table)
    rev = op_rev(table)
    for x, y, z in itertools.product(range(n), repeat=3):
        if eval_eq_21714(table, x, y, z) != eval_eq_24200(rev, x, z, y):
            return False
        if eval_eq_21864(table, x, y, z) != eval_eq_24199(rev, x, y, z):
            return False
        if eval_eq_21865(table, x, y, z) != eval_eq_24197(rev, x, z, y):
            return False
        for w in range(n):
            if eval_eq_21866(table, x, y, z, w) != eval_eq_24201(rev, x, w, z, y):
                return False
    return True


def sha256_file(path: Path) -> str:
    """Compute hex SHA-256 digest of a file."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_audit(n3_sample_size: int = 5000, seed: int = 20261205) -> Dict[str, object]:
    """Run exhaustive n=1, n=2 checks and seeded n=3 sample check."""
    eq_ids = [21714, 24200, 21864, 24199, 21865, 24197, 21866, 24201]

    m1 = all_magmas(1)
    n1_counts = {eq: sum(1 for t in m1 if satisfies_equation(t, eq)) for eq in eq_ids}
    n1_duality_ok = all(verify_pointwise_duality(t) for t in m1)
    n1_pair_inv_ok = all(pair_map_has_left_inverse(t) for t in m1)

    m2 = all_magmas(2)
    n2_counts = {eq: sum(1 for t in m2 if satisfies_equation(t, eq)) for eq in eq_ids}
    n2_duality_ok = all(verify_pointwise_duality(t) for t in m2)
    n2_pair_inv_count = sum(1 for t in m2 if pair_map_has_left_inverse(t))

    m3 = sample_magmas(3, count=n3_sample_size, seed=seed)
    n3_counts = {eq: sum(1 for t in m3 if satisfies_equation(t, eq)) for eq in eq_ids}
    n3_duality_sample = m3[:200]
    n3_pointwise_duality_ok = all(verify_pointwise_duality(t) for t in n3_duality_sample)
    n3_global_duality_ok = all(
        satisfies_equation(t, a) == satisfies_equation(op_rev(t), b)
        for t in m3
        for a, b in DUAL_PAIRS
    )

    rp_checks = {
        n: {
            21864: satisfies_equation(right_projection_magma(n), 21864),
            21865: satisfies_equation(right_projection_magma(n), 21865),
        }
        for n in (1, 2, 3)
    }

    return {
        "n1_total": len(m1),
        "n1_counts": n1_counts,
        "n1_duality_ok": n1_duality_ok,
        "n1_pair_inv_ok": n1_pair_inv_ok,
        "n2_total": len(m2),
        "n2_counts": n2_counts,
        "n2_duality_ok": n2_duality_ok,
        "n2_pair_inv_count": n2_pair_inv_count,
        "n3_sample_size": n3_sample_size,
        "n3_seed": seed,
        "n3_counts": n3_counts,
        "n3_pointwise_duality_checked": len(n3_duality_sample),
        "n3_pointwise_duality_ok": n3_pointwise_duality_ok,
        "n3_global_duality_ok": n3_global_duality_ok,
        "right_projection_checks": rp_checks,
    }


if __name__ == "__main__":
    summary = run_audit()
    print(json.dumps(summary, indent=2, sort_keys=True))
