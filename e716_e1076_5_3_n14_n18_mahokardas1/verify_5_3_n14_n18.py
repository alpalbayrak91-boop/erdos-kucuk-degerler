#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for E716/E1076 family 5_3 (n=14..18) in erdos-kucuk-degerler.
Safe under `python3 -O` (no bare assert statements).
"""
import base64
import hashlib
import itertools
import json
import os
import zlib


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def valid_params(n, m):
    en = n * (n - 1) // 2
    max_mult = (n - 2) // 2
    out = []
    for u in range(0, en + 1):
        D = 3 * m + u - en
        S = m - 2 * D
        if D >= 0 and S >= 0 and D <= max_mult * u:
            if D == 0 or u >= 1:
                out.append((D, S, u))
    return out


def verify_witness_dual(n, triples):
    T = set()
    for t in triples:
        require(len(t) == 3 and len(set(t)) == 3, f"bad triple {t}")
        require(all(isinstance(v, int) and 0 <= v < n for v in t), f"out-of-range triple {t}")
        T.add(tuple(sorted(t)))
    require(len(T) == len(triples), "duplicate triples")
    # Method 1: 5-subset scan
    for S5 in itertools.combinations(range(n), 5):
        c = sum(1 for t in itertools.combinations(S5, 3) if t in T)
        require(c < 3, f"5-subset {S5} spans {c} >= 3 triples")
    # Method 2: bitmask triple-of-triples scan
    masks = [sum(1 << v for v in t) for t in T]
    for a, b, c in itertools.combinations(masks, 3):
        require((a | b | c).bit_count() > 5, "3 triples span <= 5 vertices")
    pair_cnt = {}
    pair_tr = {}
    for t in T:
        for p in itertools.combinations(t, 2):
            pair_cnt[p] = pair_cnt.get(p, 0) + 1
            pair_tr.setdefault(p, []).append(t)
    require(all(c <= 2 for c in pair_cnt.values()), "codegree > 2")
    U = set((i, j) for i in range(n) for j in range(i + 1, n) if pair_cnt.get((i, j), 0) == 0)
    D = 0
    for p, tlist in pair_tr.items():
        if len(tlist) == 2:
            D += 1
            c = (set(tlist[0]) - set(p)).pop()
            d = (set(tlist[1]) - set(p)).pop()
            diag = (min(c, d), max(c, d))
            require(diag in U, f"missing diagonal {diag} not in U")
    S = len(T) - 2 * D
    require(5 * D + 3 * S + len(U) == n * (n - 1) // 2, "edge count mismatch")
    return len(T), D, S, len(U)


def verify_integer_farkas_record(rec):
    n, D, S = rec["n"], rec["D"], rec["S"]
    U_set = set((min(a, b), max(a, b)) for a, b in rec["U_edges"])
    E_list = [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in U_set]
    E_idx = {e: idx for idx, e in enumerate(E_list)}
    nE = len(E_list)
    y = rec["y"]
    require(isinstance(y, list) and len(y) == nE + 2 and all(isinstance(v, int) for v in y), "bad y")
    yb = sum(yi * bi for yi, bi in zip(y, [1] * nE + [D, S]))
    pen = 0
    for (c, d) in sorted(U_set):
        others = [v for v in range(n) if v != c and v != d]
        for a, b in itertools.combinations(others, 2):
            e5 = [(a, b), (min(a, c), max(a, c)), (min(b, c), max(b, c)), (min(a, d), max(a, d)), (min(b, d), max(b, d))]
            if all(e in E_idx for e in e5):
                s = sum(y[E_idx[e]] for e in e5) + y[nE]
                if s < 0:
                    pen += -s
    for a, b, c in itertools.combinations(range(n), 3):
        e1, e2, e3 = (a, b), (a, c), (b, c)
        if e1 in E_idx and e2 in E_idx and e3 in E_idx:
            s = y[E_idx[e1]] + y[E_idx[e2]] + y[E_idx[e3]] + y[nE + 1]
            if s < 0:
                pen += -s
    lhs = yb + pen
    require(lhs < 0 and lhs == rec["lhs"], f"Farkas check failed: lhs={lhs}")
    return lhs


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    for n, m_lo in [(14, 36), (15, 41), (16, 47), (17, 53), (18, 60)]:
        for m in range(m_lo, m_lo + 10):
            require(len(valid_params(n, m)) == 0, f"arith failed n={n} m={m}")
    for exp_n, exp_m, exp_D, exp_S, exp_U, fname in [
        (15, 38, 15, 8, 6, "5_3_n15_v38_class2_mahokardas1.json"),
        (17, 50, 22, 6, 8, "5_3_n17_v50_mahokardas1.json"),
        (18, 56, 26, 4, 11, "5_3_n18_v56_mahokardas1.json"),
    ]:
        obj = json.load(open(os.path.join(here, fname), encoding="utf-8"))
        require((exp_m, exp_D, exp_S, exp_U) == verify_witness_dual(exp_n, obj["uclular"]), fname)
    b64_str = "".join(open(os.path.join(here, "farkas_5_3_n14_n18_mahokardas1_20261214.json.zlib.b64"), encoding="utf-8").read().split())
    raw_json = zlib.decompress(base64.b64decode(b64_str))
    certs = json.loads(raw_json.decode("utf-8"))
    f_tot = t_tot = 0
    for key, exp_t, exp_f, exp_tr in [("n14_m35", 5, 5, 0), ("n15_m40", 42, 41, 1), ("n16_m46", 42, 41, 1), ("n17_m52", 105, 103, 2), ("n18_m59", 37, 37, 0)]:
        recs = certs[key]
        require(len(recs) == exp_t, key)
        fc = tc = 0
        for rec in recs:
            if rec["method"] == "FARKAS_INT":
                verify_integer_farkas_record(rec)
                fc += 1
            else:
                require(rec["highs_milp"] == "INFEASIBLE" and rec["cpsat"] == "INFEASIBLE" and rec["cadical195"] == "UNSAT", key)
                tc += 1
        require(fc == exp_f and tc == exp_tr, key)
        f_tot += fc; t_tot += tc
    print(f"STANDALONE_5_3_N14_N18_OK (farkas={f_tot}, triple={t_tot}, sha256_16={hashlib.sha256(raw_json).hexdigest()[:16]})")


if __name__ == "__main__":
    main()
