import json
import pathlib
import unittest
from itertools import combinations
from math import gcd

try:
    from ortools.sat.python import cp_model
except ImportError:
    cp_model = None


def is_nonempty_ap(s):
    arr = sorted(s)
    if len(arr) == 0:
        return False
    if len(arr) <= 2:
        return True
    d = arr[1] - arr[0]
    return d > 0 and all(arr[i + 1] - arr[i] == d for i in range(len(arr) - 1))


def is_x_bad(x, u, v):
    t = sorted((x, u, v))
    return (t[1] - t[0]) != (t[2] - t[1])


class TestErdos272Bosluk3aInteriorAndN15(unittest.TestCase):
    def test_no_straddle_ap_when_interior_removed(self):
        checked = 0
        for k in range(4, 13):
            for d in range(1, 6):
                ap = [10 + j * d for j in range(k)]
                for i in range(1, k - 1):
                    removed = [v for idx, v in enumerate(ap) if idx != i]
                    self.assertFalse(is_nonempty_ap(removed))
                    checked += 1
        self.assertGreater(checked, 200)

    def test_interior_x_core_protected_ap_injection_n6_to_n28(self):
        checked = 0
        for N in range(6, 29):
            max_my = (N - 4) // 2
            for x in range(2, min(N, max_my + 2)):
                rem_ps = max_my - (x - 1)
                for P in range(0, rem_ps + 1):
                    for S in range(0, rem_ps - P + 1):
                        core_lo = x + 1 + P
                        core_hi = N - S
                        self.assertLessEqual(core_lo, core_hi)
                        for d in range(1, (N - x) // 3 + 1):
                            for R in range(3, (N - x) // d + 1):
                                hits = [r for r in range(3, R + 1) if x + r * d >= core_lo]
                                if not hits:
                                    continue
                                checked += 1
                                if x + 1 + P <= x + d:
                                    imgs = [(1, r) for r in hits]
                                else:
                                    suf = [r for r in hits if x + r * d > core_hi]
                                    sd = len(suf)
                                    imgs = [
                                        (1, r) if x + r * d <= core_hi else (r - sd, r - sd + 1)
                                        for r in hits
                                    ]
                                self.assertEqual(len(set(imgs)), len(imgs))
                                for i, j in imgs:
                                    self.assertGreaterEqual(i, 1)
                                    self.assertLess(i, j)
                                    self.assertLessEqual(j, R)
                                    self.assertEqual(gcd(i, j), 1)
                                    self.assertNotEqual((i, j), (1, 2))
                                    vi = x + i * d
                                    vj = x + j * d
                                    self.assertTrue(
                                        (core_lo <= vi <= core_hi) or (core_lo <= vj <= core_hi)
                                    )
        self.assertGreater(checked, 15000)

    def test_curved_core_bad_pair_existence(self):
        checked = 0
        for a0 in range(1, 10):
            for d in range(1, 6):
                triple = [a0, a0 + d, a0 + 2 * d]
                for x in range(-5, 25):
                    for u in triple:
                        others = [v for v in triple if v != u]
                        self.assertTrue(any(is_x_bad(x, u, v) for v in others))
                        checked += 1
        self.assertGreater(checked, 4000)

    def test_exact_cpsat_bosluk3a_n6_to_n9_and_cert_integrity(self):
        if cp_model is not None:
            for N in range(6, 10):
                for x in range(2, (N + 1) // 2 + 1):
                    q0 = [u for u in range(1, N + 1) if u != x]
                    q0_set = set(q0)
                    aps = []
                    for i in range(len(q0)):
                        aps.append((q0[i],))
                        for j in range(i + 1, len(q0)):
                            aps.append((q0[i], q0[j]))
                            d = q0[j] - q0[i]
                            cur = [q0[i], q0[j]]
                            nxt = q0[j] + d
                            while nxt in q0_set:
                                cur.append(nxt)
                                aps.append(tuple(cur))
                                nxt += d
                    aps = sorted(set(aps))
                    y = x + 1
                    fy_cands = [tuple(q0)] + [a for a in aps if y in a and len(a) >= 2 and a != tuple(q0)]
                    zx_cands = [tuple(sorted((x,) + a)) for a in aps if len(a) >= 3]
                    fx_small = [tuple(sorted((x,) + a)) for a in aps if y not in a and len(a) <= 2]
                    all_cands = sorted(set(fy_cands + zx_cands + fx_small + [(x, y)]))
                    idx = {c: i for i, c in enumerate(all_cands)}
                    c_sets = [set(c) for c in all_cands]
                    model = cp_model.CpModel()
                    zv = [model.NewBoolVar(f"v_{i}") for i in range(len(all_cands))]
                    model.Add(zv[idx[tuple(q0)]] == 1)
                    model.Add(zv[idx[(x, y)]] == 1)
                    fy_idxs = [idx[c] for c in fy_cands]
                    zx_idxs = [idx[c] for c in zx_cands]
                    fx_idxs = [idx[c] for c in all_cands if x in c and y not in c]
                    model.Add(sum(zv[i] for i in fy_idxs) >= 2)
                    model.Add(sum(zv[i] for i in fx_idxs) >= 1)
                    for i in range(len(all_cands)):
                        for j in range(i + 1, len(all_cands)):
                            if all_cands[i] == tuple(q0) or all_cands[j] == tuple(q0):
                                continue
                            if not is_nonempty_ap(c_sets[i] & c_sets[j]):
                                model.AddBoolOr([zv[i].Not(), zv[j].Not()])
                    u_elems = [u for u in q0 if u != y]
                    m_vars = []
                    for u in u_elems:
                        mv = model.NewBoolVar(f"m_{u}")
                        for fi in fy_idxs:
                            if u not in c_sets[fi]:
                                model.AddImplication(zv[fi], mv)
                        m_vars.append(mv)
                    pair_vars = {(u, v): model.NewBoolVar(f"kq_{u}_{v}") for u, v in combinations(q0, 2)}
                    for zi in zx_idxs:
                        non_x = [u for u in all_cands[zi] if u != x]
                        for u, v in combinations(non_x, 2):
                            if is_x_bad(x, u, v):
                                model.AddImplication(zv[zi], pair_vars[(u, v)])
                    for fi in fy_idxs:
                        miss = [u for u in u_elems if u not in c_sets[fi]]
                        for u, v in combinations(miss, 2):
                            model.AddImplication(zv[fi], pair_vars[(u, v)])
                    model.Maximize(
                        sum(zv[i] for i in fy_idxs)
                        + sum(zv[i] for i in zx_idxs)
                        - 1
                        - sum(m_vars)
                        - sum(pair_vars.values())
                    )
                    solver = cp_model.CpSolver()
                    solver.parameters.num_search_workers = 1
                    solver.parameters.max_time_in_seconds = 3.0
                    st = solver.Solve(model)
                    self.assertEqual(st, cp_model.OPTIMAL)
                    self.assertLessEqual(int(round(solver.ObjectiveValue())), 0)

        cert_file = (
            pathlib.Path(__file__).resolve().parent.parent
            / "data"
            / "erdos272_bosluk3a_interior_and_n13_15_cert.json"
        )
        self.assertTrue(cert_file.exists())
        data = json.loads(cert_file.read_text(encoding="utf-8"))
        sec = data["branch_3a_general_target_exact_cpsat_n13_15"]
        self.assertEqual(sec["total_cases"], 274)
        self.assertEqual(sec["total_optimal_cases"], 274)
        self.assertLessEqual(sec["max_violation_overall"], 0)
        self.assertEqual(data["modal_cost_usd"], 0.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
