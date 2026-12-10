"""Parking-Function Displacement Endomorphism and Fiber-Collision Spectrum.

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Package: SAAT-mulayimabi98-202612102020 | Topic: KONU-12-NE-YAPABILIRIZ | Task: IS-KESIF-01

Implements:
1. Classical and k-Naples parking processes and shifted displacement endomorphisms.
2. Backward partition-splitting bijection for exact fiber sizes f_n(d) = |disp^{-1}(d)|.
3. Full and symmetry-reduced tensor-product partition DP for exact collision counts
   C(n) = sum_{d in S_n} f_n(d)^2 (n = 1..18).
4. Backward partition-splitting DFS for exact distinct fiber-size counts M(n) (n = 1..9).
"""

import argparse
from collections import Counter, defaultdict
import hashlib
import itertools
import json
import math
import time


def park_classical(pref):
    """Return displacement tuple (d_1, ..., d_n) for classical parking, or None if invalid."""
    n = len(pref)
    occ = [False] * (n + 1)
    disp = [0] * n
    for i, a in enumerate(pref):
        spot = a
        while spot <= n and occ[spot]:
            spot += 1
        if spot > n:
            return None
        occ[spot] = True
        disp[i] = spot - a
    return tuple(disp)


def shifted_disp_map(pref):
    """Classical shifted displacement endomorphism D(pref)_i = d_i(pref) + 1."""
    d = park_classical(pref)
    if d is None:
        return None
    return tuple(x + 1 for x in d)


def park_k_naples(pref, k=1):
    """Return signed displacement tuple for k-Naples parking, or None if invalid."""
    n = len(pref)
    occ = [False] * (n + 1)
    disp = [0] * n
    for i, a in enumerate(pref):
        if not occ[a]:
            spot = a
        else:
            spot = None
            for step in range(1, k + 1):
                cand = a - step
                if cand >= 1 and not occ[cand]:
                    spot = cand
                    break
            if spot is None:
                cand = a + 1
                while cand <= n and occ[cand]:
                    cand += 1
                if cand > n:
                    return None
                spot = cand
        occ[spot] = True
        disp[i] = spot - a
    return tuple(disp)


def split_transitions(lam, d):
    """Backward interval-splitting transitions from partition lam under displacement d."""
    res = Counter()
    counts = Counter(lam)
    for m, mult in counts.items():
        if m <= d:
            continue
        idx = lam.index(m)
        base = lam[:idx] + lam[idx + 1:]
        for a in range(d, m):
            b = m - 1 - a
            parts = list(base)
            if a > 0:
                parts.append(a)
            if b > 0:
                parts.append(b)
            parts.sort()
            res[tuple(parts)] += mult
    return res


def compute_C_full_dp(n):
    """Unreduced tensor-product partition DP returning (|PF_n|, C(n))."""
    state = {((n,), (n,)): 1}
    state1 = {(n,): 1}
    for i in range(n, 0, -1):
        active_lams = set()
        for l1, l2 in state:
            active_lams.add(l1)
            active_lams.add(l2)
        trans = {lam: [split_transitions(lam, d) for d in range(i)] for lam in active_lams}
        new_state = defaultdict(int)
        for (l1, l2), coeff in state.items():
            t1_list = trans[l1]
            t2_list = trans[l2]
            for d in range(i):
                t1 = t1_list[d]
                t2 = t2_list[d]
                if not t1 or not t2:
                    continue
                for nl1, w1 in t1.items():
                    for nl2, w2 in t2.items():
                        new_state[(nl1, nl2)] += coeff * w1 * w2
        state = new_state

        new_state1 = defaultdict(int)
        for lam, coeff in state1.items():
            for d in range(i):
                for nlam, w in split_transitions(lam, d).items():
                    new_state1[nlam] += coeff * w
        state1 = new_state1
    return state1[()], state[((), ())]


def compute_C_sym_dp(n):
    """Symmetry-reduced tensor-product partition DP returning exact C(n) = sum_d f_n(d)^2."""
    state = {((n,), (n,)): 1}
    for i in range(n, 0, -1):
        active_lams = set()
        for l1, l2 in state:
            active_lams.add(l1)
            active_lams.add(l2)
        trans = {lam: [split_transitions(lam, d) for d in range(i)] for lam in active_lams}
        new_state = defaultdict(int)
        for (l1, l2), coeff in state.items():
            t1_list = trans[l1]
            t2_list = trans[l2]
            if l1 == l2:
                for d in range(i):
                    t1 = t1_list[d]
                    if not t1:
                        continue
                    items = list(t1.items())
                    length = len(items)
                    for a_idx in range(length):
                        nl1, w1 = items[a_idx]
                        new_state[(nl1, nl1)] += coeff * w1 * w1
                        for b_idx in range(a_idx + 1, length):
                            nl2, w2 = items[b_idx]
                            pair = (nl1, nl2) if nl1 < nl2 else (nl2, nl1)
                            new_state[pair] += coeff * w1 * w2
            else:
                for d in range(i):
                    t1 = t1_list[d]
                    t2 = t2_list[d]
                    if not t1 or not t2:
                        continue
                    for nl1, w1 in t1.items():
                        for nl2, w2 in t2.items():
                            if nl1 == nl2:
                                new_state[(nl1, nl1)] += 2 * coeff * w1 * w2
                            elif nl1 < nl2:
                                new_state[(nl1, nl2)] += coeff * w1 * w2
                            else:
                                new_state[(nl2, nl1)] += coeff * w1 * w2
        state = new_state
    return state[((), ())]


def compute_fiber_spectrum_dfs(n):
    """Backward partition-splitting DFS returning dict with M(n), U(n), C(n), pf_count, max_fiber."""
    trans_cache = {}

    def get_trans(lam, d):
        key = (lam, d)
        if key not in trans_cache:
            trans_cache[key] = split_transitions(lam, d)
        return trans_cache[key]

    fiber_vals = set()
    c_sum = 0
    u_cnt = 0
    total_pf = 0
    max_f = 0

    def dfs(i, dist):
        nonlocal c_sum, u_cnt, total_pf, max_f
        if i == 0:
            val = dist[()]
            fiber_vals.add(val)
            c_sum += val * val
            total_pf += val
            if val == 1:
                u_cnt += 1
            if val > max_f:
                max_f = val
            return
        for d in range(i):
            ndist = defaultdict(int)
            for lam, w in dist.items():
                for nlam, tw in get_trans(lam, d).items():
                    ndist[nlam] += w * tw
            dfs(i - 1, ndist)

    dfs(n, {(n,): 1})
    return {
        "n": n,
        "pf_count": total_pf,
        "M": len(fiber_vals),
        "U": u_cnt,
        "C": c_sum,
        "max_fiber": max_f,
    }


def compute_bruteforce(n):
    """Exact brute-force enumeration of all parking functions of length n."""
    fibers = Counter()
    fixed_pts = 0
    d3_eq_d = True
    for pref in itertools.product(range(1, n + 1), repeat=n):
        d = park_classical(pref)
        if d is None:
            continue
        fibers[d] += 1
        d1 = tuple(x + 1 for x in d)
        if d1 == pref:
            fixed_pts += 1
        d2 = shifted_disp_map(d1)
        d3 = shifted_disp_map(d2)
        if d3 != d1:
            d3_eq_d = False
    return {
        "n": n,
        "pf_count": sum(fibers.values()),
        "img_size": len(fibers),
        "fixed_pts": fixed_pts,
        "d3_eq_d": d3_eq_d,
        "U": sum(1 for v in fibers.values() if v == 1),
        "C": sum(v * v for v in fibers.values()),
        "M": len(set(fibers.values())),
        "max_fiber": max(fibers.values()),
    }


def build_report():
    t_start = time.time()
    c_table = []
    for n in range(1, 19):
        t0 = time.time()
        cn = compute_C_sym_dp(n)
        dt = time.time() - t0
        pf = (n + 1) ** (n - 1)
        h2 = 2.0 * math.log2(pf) - math.log2(cn)
        h_unif = math.log2(math.factorial(n))
        ratio = h2 / h_unif if h_unif > 0 else 1.0
        c_table.append({
            "n": n,
            "pf_count": str(pf),
            "C": str(cn),
            "H2_bits": round(h2, 6),
            "log2_n_fact": round(h_unif, 6),
            "H2_over_log2_n_fact": round(ratio, 6),
            "elapsed_s": round(dt, 4),
        })

    m_table = []
    for n in range(1, 10):
        t0 = time.time()
        spec = compute_fiber_spectrum_dfs(n)
        spec["elapsed_s"] = round(time.time() - t0, 4)
        assert spec["C"] == int(c_table[n - 1]["C"])
        assert spec["U"] == math.factorial(n - 1)
        assert spec["pf_count"] == (n + 1) ** (n - 1)
        m_table.append(spec)

    return {
        "package": "SAAT-mulayimabi98-202612102020",
        "topic": "KONU-12-NE-YAPABILIRIZ",
        "task_id": "IS-KESIF-01",
        "C_sequence_n1_to_18": [int(r["C"]) for r in c_table],
        "M_sequence_n1_to_9": [r["M"] for r in m_table],
        "U_sequence_n1_to_9": [r["U"] for r in m_table],
        "C_table": c_table,
        "M_table": m_table,
        "total_elapsed_s": round(time.time() - t_start, 4),
    }


def main():
    parser = argparse.ArgumentParser(description="Parking-function displacement fiber spectrum.")
    parser.add_argument("--out", default="", help="Optional output JSON path.")
    args = parser.parse_args()
    out = build_report()
    raw = json.dumps(out, indent=2) + "\n"
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(raw)
    print("C(1..18):", ",".join(str(x) for x in out["C_sequence_n1_to_18"]))
    print("M(1..9):", ",".join(str(x) for x in out["M_sequence_n1_to_9"]))
    print("U(1..9):", ",".join(str(x) for x in out["U_sequence_n1_to_9"]))
    print(f"JSON_BYTES={len(raw)} JSON_SHA256={sha} ELAPSED_S={out['total_elapsed_s']}")


if __name__ == "__main__":
    main()
