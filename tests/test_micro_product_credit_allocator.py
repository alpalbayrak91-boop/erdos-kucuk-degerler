"""
Independent audit & unit test suite for tools/micro_product_credit_allocator.py
(STRAT-39A9448FF4 / EYLEM-131521).
"""

import io
import os
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from typing import Dict, List, Tuple

TOOLS_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools"))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

import micro_product_credit_allocator as mod
from micro_product_credit_allocator import (
    GrantPackage,
    MicroProductDemand,
    allocate_zero_cash_credits,
    verify_zero_cash_invariants,
)


def exact_max_allocation_usd(
    grants: List[GrantPackage],
    demands: List[MicroProductDemand],
) -> Tuple[int, Dict[str, str]]:
    """Exact max-flow over single_product_lock assignments (Edmonds-Karp)."""
    products = sorted({d.product_name for d in demands})
    locked_grants = [g for g in grants if g.single_product_lock]

    def max_flow_for_locks(lock_map: Dict[str, str]) -> int:
        n_g = len(grants)
        n_d = len(demands)
        src = 0
        snk = 1 + n_g + n_d
        adj: List[Dict[int, int]] = [{} for _ in range(snk + 1)]

        def add_edge(u: int, v: int, cap: int) -> None:
            if cap <= 0:
                return
            adj[u][v] = adj[u].get(v, 0) + cap
            adj[v].setdefault(u, 0)

        for i, g in enumerate(grants):
            add_edge(src, 1 + i, g.credit_usd)
        for j, d in enumerate(demands):
            add_edge(1 + n_g + j, snk, d.required_usd)
        for i, g in enumerate(grants):
            for j, d in enumerate(demands):
                if d.category not in g.allowed_categories:
                    continue
                if g.single_product_lock and lock_map.get(g.grant_id) != d.product_name:
                    continue
                add_edge(1 + i, 1 + n_g + j, min(g.credit_usd, d.required_usd))

        flow = 0
        while True:
            parent = [-1] * (snk + 1)
            parent[src] = src
            queue = [src]
            for u in queue:
                if u == snk:
                    break
                for v, cap in adj[u].items():
                    if parent[v] == -1 and cap > 0:
                        parent[v] = u
                        queue.append(v)
            if parent[snk] == -1:
                break
            bottleneck = 10**18
            v = snk
            while v != src:
                u = parent[v]
                bottleneck = min(bottleneck, adj[u][v])
                v = u
            v = snk
            while v != src:
                u = parent[v]
                adj[u][v] -= bottleneck
                adj[v][u] += bottleneck
                v = u
            flow += bottleneck
        return flow

    best_flow = -1
    best_locks: Dict[str, str] = {}

    def dfs(idx: int, cur_locks: Dict[str, str]) -> None:
        nonlocal best_flow, best_locks
        if idx == len(locked_grants):
            val = max_flow_for_locks(cur_locks)
            if val > best_flow:
                best_flow = val
                best_locks = dict(cur_locks)
            return
        g = locked_grants[idx]
        for p in products:
            cur_locks[g.grant_id] = p
            dfs(idx + 1, cur_locks)

    dfs(0, {})
    return best_flow, best_locks


class TestMicroProductCreditAllocator(unittest.TestCase):
    def test_baseline_self_test_output(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            mod.run_self_tests()
        self.assertEqual(
            buf.getvalue().strip(),
            "SELF_TEST_OK: total_allocated_usd=4800 remaining_pool_usd=200 cash_overrun_usd=0",
        )

    def test_input_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            allocate_zero_cash_credits(
                [GrantPackage("G1", "P", -1, 30, {"api"}, False)],
                [],
            )
        with self.assertRaises(ValueError):
            allocate_zero_cash_credits(
                [GrantPackage("G1", "P", 100, 0, {"api"}, False)],
                [],
            )
        with self.assertRaises(ValueError):
            allocate_zero_cash_credits(
                [],
                [MicroProductDemand("Muhur", "api", -50, 1)],
            )

    def test_scarcity_zero_cash_overrun(self) -> None:
        grants = [
            GrantPackage("G-SHORT", "CloudA", 300, 15, {"compute"}, False),
            GrantPackage("G-LOCK", "CloudB", 400, 60, {"compute", "gpu"}, True),
        ]
        demands = [
            MicroProductDemand("Muhur", "compute", 500, priority=1),
            MicroProductDemand("Altech", "gpu", 600, priority=2),
        ]
        allocs, rem, unfulfilled = allocate_zero_cash_credits(grants, demands)
        self.assertTrue(verify_zero_cash_invariants(grants, demands, allocs, rem, unfulfilled))
        self.assertEqual(sum(a.allocated_usd for a in allocs), 500)
        self.assertEqual(rem["G-SHORT"], 0)
        self.assertEqual(rem["G-LOCK"], 200)
        self.assertEqual(sum(unfulfilled.values()), 600)

    def test_fefo_lock_starvation_counterexample(self) -> None:
        grants = [
            GrantPackage("G-LOCKED-2500", "CloudB", 2500, 30, {"api", "gpu"}, True),
        ]
        demands = [
            MicroProductDemand("ProductA", "api", 100, priority=1),
            MicroProductDemand("ProductB", "gpu", 2500, priority=2),
        ]
        allocs, rem, unfulfilled = allocate_zero_cash_credits(grants, demands)
        self.assertTrue(verify_zero_cash_invariants(grants, demands, allocs, rem, unfulfilled))
        greedy_total = sum(a.allocated_usd for a in allocs)
        exact_total, best_locks = exact_max_allocation_usd(grants, demands)

        self.assertEqual(greedy_total, 100)
        self.assertEqual(rem["G-LOCKED-2500"], 2400)
        self.assertEqual(exact_total, 2500)
        self.assertEqual(best_locks, {"G-LOCKED-2500": "ProductB"})
        self.assertEqual(exact_total - greedy_total, 2400)

    def test_opt_o_assert_stripping_vulnerability(self) -> None:
        probe = (
            f"import sys; sys.path.insert(0, {TOOLS_DIR!r}); "
            "import micro_product_credit_allocator as m; "
            "g=[m.GrantPackage('G','C',100,30,{'api'},True)]; "
            "d=[m.MicroProductDemand('A','api',100,1)]; "
            "bad_alloc=[m.AllocationRecord('A','G',999), m.AllocationRecord('B','G',999)]; "
            "print(m.verify_zero_cash_invariants(g,d,bad_alloc,{'G':-500},{'A:api:0':0}))"
        )
        res_normal = subprocess.run([sys.executable, "-c", probe], capture_output=True, text=True)
        res_opt = subprocess.run([sys.executable, "-O", "-c", probe], capture_output=True, text=True)
        self.assertNotEqual(res_normal.returncode, 0)
        self.assertEqual(res_opt.returncode, 0)
        self.assertEqual(res_opt.stdout.strip(), "True")


if __name__ == "__main__":
    unittest.main(verbosity=2)
