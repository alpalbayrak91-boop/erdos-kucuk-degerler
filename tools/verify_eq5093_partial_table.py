"""Verification & greedy partial-table builder for Kisielewicz's E5093 & dual E41179.

Reference: teorth/equational_theories Issue #1529 & PR #1534.
- E5093:  x = y * (y * (y * (x * (z * y))))
- E41179: x = ((((y * z) * x) * y) * y) * y

Provides:
1. Exhaustive finite-magma verification for n = 1, 2, 3 (all n^(n^2) tables)
   and n = 4 (all (4!)^4 = 331,776 left-surjective magmas, exhaustive over 4^16
   by E5093_left_surjective).
2. Greedy admissible partial-table extension (fresh-edge step or Issue #1529
   3-step chain u -y-> v -y-> w -y-> x) producing a nontrivial E5093-consistent
   partial model with |dom| >= 100 and explicit non-injectivity witnesses for L_y.
"""

from __future__ import annotations

import argparse
import itertools
import json
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple


def satisfies_e5093_total(table: Sequence[Sequence[int]], n: int) -> bool:
    """Return True iff the total n x n magma table satisfies E5093."""
    for x in range(n):
        for y in range(n):
            row_y = table[y]
            for z in range(n):
                a = table[z][y]
                u = table[x][a]
                if row_y[row_y[row_y[u]]] != x:
                    return False
    return True


def satisfies_e41179_total(table: Sequence[Sequence[int]], n: int) -> bool:
    """Return True iff the total n x n magma table satisfies E41179."""
    for x in range(n):
        for y in range(n):
            for z in range(n):
                a = table[y][z]
                u = table[a][x]
                v = table[u][y]
                w = table[v][y]
                if table[w][y] != x:
                    return False
    return True


def exhaustive_finite_check(n: int) -> Dict[str, object]:
    """Exhaustively count E5093 and E41179 models of order n (n in {1, 2, 3, 4}).

    For n in {1, 2, 3}, enumerates all n^(n^2) magmas directly.
    For n == 4, enumerates all (4!)^4 = 331,776 left-surjective magmas; by
    E5093_left_surjective every E5093 magma must have every row surjective,
    so this is mathematically exhaustive over all 4^16 magmas (and by duality,
    exhaustive for E41179 via opposite tables).
    """
    if n in (1, 2, 3):
        total_checked = 0
        e5093_models = 0
        e41179_models = 0
        for flat in itertools.product(range(n), repeat=n * n):
            total_checked += 1
            tbl = [flat[i * n : (i + 1) * n] for i in range(n)]
            if satisfies_e5093_total(tbl, n):
                e5093_models += 1
            if satisfies_e41179_total(tbl, n):
                e41179_models += 1
        return {
            "n": n,
            "mode": "full_enumeration",
            "total_space": n ** (n * n),
            "tables_checked": total_checked,
            "e5093_models": e5093_models,
            "e41179_models": e41179_models,
        }
    if n == 4:
        perms = list(itertools.permutations(range(4)))
        total_checked = 0
        e5093_models = 0
        for tbl in itertools.product(perms, repeat=4):
            total_checked += 1
            if satisfies_e5093_total(tbl, 4):
                e5093_models += 1
        return {
            "n": 4,
            "mode": "left_surjective_exhaustive",
            "total_space": 4 ** 16,
            "tables_checked": total_checked,
            "e5093_models": e5093_models,
            "e41179_models": e5093_models,
        }
    raise ValueError(f"Unsupported order n={n}; expected n in {{1, 2, 3, 4}}")


@dataclass
class PartialE5093Model:
    """Greedy admissible partial-table builder for E5093 (Issue #1529)."""

    dom_size: int = 2
    table: Dict[Tuple[int, int], int] = field(default_factory=dict)
    steps: List[Tuple[object, ...]] = field(default_factory=list)

    def alloc(self) -> int:
        elem = self.dom_size
        self.dom_size += 1
        return elem

    def find_pending_chain(self) -> Optional[Tuple[str, int, int, int, int, Optional[int], Optional[int]]]:
        """Find the first defined (x, y, z) triple whose L_y^3(x * (z * y)) chain is incomplete."""
        for (z, y), a in self.table.items():
            for x in range(self.dom_size):
                u = self.table.get((x, a))
                if u is None:
                    continue
                v = self.table.get((y, u))
                if v is None:
                    return ("chain3", x, y, z, u, None, None)
                w = self.table.get((y, v))
                if w is None:
                    return ("chain2", x, y, z, u, v, None)
                r = self.table.get((y, w))
                if r is None:
                    return ("chain1", x, y, z, u, v, w)
                if r != x:
                    raise AssertionError(
                        f"E5093 contradiction at (x={x}, y={y}, z={z}): L_y^3(u)={r} != {x}"
                    )
        return None

    def next_undefined_pair(self) -> Tuple[int, int]:
        """Return next undefined (p, q) in Cantor shell order (max(p, q), p, q)."""
        for m in range(self.dom_size):
            for p in range(m + 1):
                if (p, m) not in self.table:
                    return (p, m)
            for q in range(m):
                if (m, q) not in self.table:
                    return (m, q)
        raise RuntimeError("No undefined pair found in finite partial table")

    def step(self) -> str:
        """Execute one greedy extension step (chain closure or single fresh edge)."""
        pending = self.find_pending_chain()
        if pending is not None:
            kind, x, y, z, u, v, w = pending
            if kind == "chain3":
                v_new = self.alloc()
                w_new = self.alloc()
                self.table[(y, u)] = v_new
                self.table[(y, v_new)] = w_new
                self.table[(y, w_new)] = x
                self.steps.append(("chain3", x, y, z, u, v_new, w_new))
            elif kind == "chain2":
                assert v is not None
                w_new = self.alloc()
                self.table[(y, v)] = w_new
                self.table[(y, w_new)] = x
                self.steps.append(("chain2", x, y, z, u, v, w_new))
            elif kind == "chain1":
                assert v is not None and w is not None
                self.table[(y, w)] = x
                self.steps.append(("chain1", x, y, z, u, v, w))
            return kind

        p, q = self.next_undefined_pair()
        fresh = self.alloc()
        self.table[(p, q)] = fresh
        self.steps.append(("fresh", p, q, fresh))
        return "fresh"

    def run_steps(self, num_steps: int) -> None:
        for _ in range(num_steps):
            self.step()

    def verify_e5093_all_defined(self) -> int:
        """Verify E5093 on every fully defined (x, y, z) triple; return count checked."""
        checked = 0
        for (z, y), a in self.table.items():
            for x in range(self.dom_size):
                u = self.table.get((x, a))
                if u is None:
                    continue
                v = self.table.get((y, u))
                if v is None:
                    continue
                w = self.table.get((y, v))
                if w is None:
                    continue
                r = self.table.get((y, w))
                if r is None:
                    continue
                if r != x:
                    raise AssertionError(
                        f"E5093 violation at (x={x}, y={y}, z={z}): got {r}, expected {x}"
                    )
                checked += 1
        return checked

    def verify_dual_e41179_all_defined(self) -> int:
        """Verify E41179 on the dual partial table T_op(a, b) = T(b, a)."""
        dual = {(b, a): val for (a, b), val in self.table.items()}
        checked = 0
        for (y, z), a in dual.items():
            for x in range(self.dom_size):
                u = dual.get((a, x))
                if u is None:
                    continue
                v = dual.get((u, y))
                if v is None:
                    continue
                w = dual.get((v, y))
                if w is None:
                    continue
                r = dual.get((w, y))
                if r is None:
                    continue
                if r != x:
                    raise AssertionError(
                        f"E41179 dual violation at (x={x}, y={y}, z={z}): got {r}, expected {x}"
                    )
                checked += 1
        return checked

    def find_left_noninjective_witnesses(self) -> List[Tuple[int, int, int, int]]:
        """Return witnesses (y, a, b, val) with a < b and T(y, a) == T(y, b) == val."""
        witnesses: List[Tuple[int, int, int, int]] = []
        by_y: Dict[int, Dict[int, List[int]]] = {}
        for (y, arg), val in self.table.items():
            by_y.setdefault(y, {}).setdefault(val, []).append(arg)
        for y in sorted(by_y):
            for val, args in sorted(by_y[y].items()):
                if len(args) >= 2:
                    args_sorted = sorted(args)
                    witnesses.append((y, args_sorted[0], args_sorted[1], val))
        return witnesses


def build_report(steps: int = 80) -> Dict[str, object]:
    finite_results = [exhaustive_finite_check(n) for n in (1, 2, 3, 4)]
    model = PartialE5093Model()
    model.run_steps(steps)
    checked_e5093 = model.verify_e5093_all_defined()
    checked_e41179 = model.verify_dual_e41179_all_defined()
    witnesses = model.find_left_noninjective_witnesses()
    chain_steps = sum(1 for s in model.steps if str(s[0]).startswith("chain"))
    fresh_steps = sum(1 for s in model.steps if s[0] == "fresh")
    return {
        "finite_checks": finite_results,
        "partial_table": {
            "steps": len(model.steps),
            "chain_steps": chain_steps,
            "fresh_steps": fresh_steps,
            "dom_size": model.dom_size,
            "defined_edges": len(model.table),
            "checked_e5093_triples": checked_e5093,
            "checked_dual_e41179_triples": checked_e41179,
            "nontrivial_distinct_pair": [0, 1],
            "left_noninjective_witness_count": len(witnesses),
            "first_left_noninjective_witness": list(witnesses[0]) if witnesses else None,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify E5093/E41179 finite impossibility & partial table.")
    parser.add_argument("--steps", type=int, default=80, help="Number of greedy partial-table steps (default: 80)")
    args = parser.parse_args()
    report = build_report(steps=args.steps)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
