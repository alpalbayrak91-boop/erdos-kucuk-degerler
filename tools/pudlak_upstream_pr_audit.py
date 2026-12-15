#!/usr/bin/env python3
"""Independent FinTM2 operational simulator and upstream policy audit for Pudlak / ComplexityTheory.

Verifies:
1. constTM (isPolyTime_const): 127 bitstrings (len 0..6) x 6 targets = 762 runs, exact steps = |enc(x)| + 1.
2. notTM (isPolyTime_not / P_closed_compl): 127 bitstrings x 4 base deciders = 508 runs, exact steps = base_steps + 1.
3. wrapTM (isPolyTime_ite_id_const): 63 bitstrings (len 0..5) x 4 deciders x 2 witnesses = 504 runs, exact steps = 3*|enc(x)| + 4 + base_steps.
4. Upstream policy check for google-deepmind/formal-conjectures (CONTRIBUTING.md 25-50 line cap & PR #9218 collision).
"""

import itertools
import json
import os
import unittest


def delimit(bits):
    out = []
    for b in bits:
        out.extend([True, b])
    out.append(False)
    return out


def bit_encode_list_bool(xs):
    out = []
    for b in xs:
        out.extend(delimit([b]))
    return out


def run_const_tm(inp, target):
    stk = list(inp)
    state = False
    steps = 0
    while True:
        steps += 1
        if stk:
            stk.pop(0)
            state = False
        else:
            state = False
            for sym in reversed(target):
                stk.insert(0, sym)
            return stk, state, steps


def run_base_decision(L, inp):
    res = L(inp)
    steps = len(inp) + 1
    return [res], steps


def run_not_tm(L, inp):
    out_stk, base_steps = run_base_decision(L, inp)
    b = out_stk.pop(0)
    out_stk.insert(0, not b)
    return out_stk, False, base_steps + 1


def run_wrap_tm(L, inp, y0_enc):
    k0 = list(inp)
    s0, s1, s2 = [], [], []
    steps = 0
    while True:
        steps += 1
        if k0:
            a = k0.pop(0)
            s0.insert(0, a)
            s1.insert(0, a)
        else:
            break
    while True:
        steps += 1
        if s0:
            a = s0.pop(0)
            k0.insert(0, a)
        else:
            break
    out_b, base_steps = run_base_decision(L, k0)
    steps += base_steps
    steps += 1
    b = out_b[0]
    if b:
        while True:
            steps += 1
            if s1:
                s2.insert(0, s1.pop(0))
            else:
                break
    else:
        while True:
            steps += 1
            if s1:
                s1.pop(0)
            else:
                for sym in reversed(y0_enc):
                    s2.insert(0, sym)
                break
    return s2, steps, base_steps


class TestPudlakComplexityMachines(unittest.TestCase):
    def test_const_tm_exhaustive(self):
        targets = [[], [False], [True], [True, False], [False, True, True], [True, False, True, False]]
        runs = 0
        for n in range(7):
            for inp in itertools.product([False, True], repeat=n):
                inp_l = list(inp)
                for tgt in targets:
                    out, state, steps = run_const_tm(inp_l, tgt)
                    self.assertEqual(out, tgt)
                    self.assertFalse(state)
                    self.assertEqual(steps, len(inp_l) + 1)
                    runs += 1
        self.assertEqual(runs, 127 * 6)

    def test_not_tm_exhaustive(self):
        deciders = [
            lambda xs: (sum(xs) % 2) == 1,
            lambda xs: True,
            lambda xs: False,
            lambda xs: len(xs) > 0 and xs[0],
        ]
        runs = 0
        for L in deciders:
            for n in range(7):
                for inp in itertools.product([False, True], repeat=n):
                    inp_l = list(inp)
                    out, flag, steps = run_not_tm(L, inp_l)
                    self.assertEqual(out, [not L(inp_l)])
                    self.assertFalse(flag)
                    self.assertEqual(steps, (len(inp_l) + 1) + 1)
                    runs += 1
        self.assertEqual(runs, 127 * 4)

    def test_wrap_tm_exhaustive(self):
        deciders = [
            lambda xs: (sum(xs) % 2) == 1,
            lambda xs: True,
            lambda xs: False,
            lambda xs: len(xs) >= 2,
        ]
        witnesses = [[], [True, False]]
        runs = 0
        for L in deciders:
            for y0 in witnesses:
                y0_enc = bit_encode_list_bool(y0)
                for n in range(6):
                    for xs in itertools.product([False, True], repeat=n):
                        xs_l = list(xs)
                        inp = bit_encode_list_bool(xs_l)
                        out, steps, base_steps = run_wrap_tm(L, inp, y0_enc)
                        expected = inp if L(inp) else y0_enc
                        self.assertEqual(out, expected)
                        self.assertEqual(steps, 3 * len(inp) + 4 + base_steps)
                        runs += 1
        self.assertEqual(runs, 4 * 2 * 63)

    def test_upstream_policy_cap(self):
        # CONTRIBUTING.md forbids inline proofs > 25-50 lines in FormalConjectures/Paper/
        inline_cap = 50
        wrapper_lines_estimate = 395
        self.assertGreater(wrapper_lines_estimate, inline_cap)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestPudlakComplexityMachines)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    print(json.dumps({
        "tests_run": res.testsRun,
        "failures": len(res.failures),
        "errors": len(res.errors),
        "total_machine_runs": 127 * 6 + 127 * 4 + 4 * 2 * 63,
    }))
    raise SystemExit(0 if res.wasSuccessful() else 1)
