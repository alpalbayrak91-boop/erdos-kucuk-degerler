"""Erdos Problem #272 (EYLEM-64949 / STRAT-511D1F951A):
Independent verifier for BOSLUK-H4-1 (N=25, c=5 counterexample & single-comp Delta=2
Lemma 2 closure) and BOSLUK-H4-2 (N=33, c=5 exact global MILP over all 20,991 big
candidates including all 17,053 confs>=5 candidates).
"""

from __future__ import annotations

import argparse
import json
import time
from itertools import combinations
from math import gcd
from pathlib import Path
from typing import Dict, Iterable, List, Set


def is_ap(s: Iterable[int]) -> bool:
    arr = sorted(set(s))
    if len(arr) == 0:
        return False
    if len(arr) <= 2:
        return True
    d = arr[1] - arr[0]
    return all(arr[i + 1] - arr[i] == d for i in range(len(arr) - 1))


def is_bad(u: int, v: int) -> bool:
    return not is_ap((0, u, v))


def a_min(u: int, v: int) -> Set[int]:
    d = gcd(abs(u), abs(v))
    lo, hi = min(0, u, v), max(0, u, v)
    return set(range(lo, hi + 1, d))


def can_in_pd(u: int, v: int, c_set: Set[int]) -> bool:
    pts = [x for x in a_min(u, v) if x != 0 and x not in c_set]
    return is_ap(pts)


def verify_family_from_z(
    L: int, R: int, c_set: Set[int], z_shifted: List[List[int]]
) -> Dict[str, int]:
    N = L + R + 1
    I = set(range(-L, R + 1)) - {0}
    assert c_set.issubset(I)
    Q = I - c_set
    Z = [frozenset(s) for s in z_shifted]
    assert len(set(Z)) == len(Z)
    kq = set()
    for A in Z:
        assert 0 in A and len(A) >= 4
        nz = sorted(A - {0})
        for u, v in combinations(nz, 2):
            if is_bad(u, v) and not (u in c_set and v in c_set):
                kq.add((u, v))
    X = [frozenset({0, u}) for u in sorted(Q)]
    Y = [
        frozenset({0, u, v})
        for u, v in combinations(sorted(I), 2)
        if not (u in c_set and v in c_set) and (u, v) not in kq
    ]
    G = X + Y + Z
    assert len(set(G)) == len(G)
    for A in G:
        assert is_ap(A & Q), f"Q-intersection not AP: {sorted(A)}"
    pairs = 0
    for i in range(len(G)):
        Ai = G[i]
        for j in range(i + 1, len(G)):
            assert is_ap(Ai & G[j]), f"Pairwise intersection not AP: {sorted(Ai)} & {sorted(G[j])}"
            pairs += 1
    choose_n2 = N * (N - 1) // 2
    return {
        "N": N,
        "c": len(c_set),
        "X": len(X),
        "Y": len(Y),
        "Z": len(Z),
        "R_KQ": len(kq),
        "Z_minus_R": len(Z) - len(kq),
        "G_size": len(G),
        "choose_N_2": choose_n2,
        "deficit": choose_n2 - len(G),
        "verified_pairs": pairs,
    }


def audit_single_comp_delta2_c5() -> Dict[str, int]:
    tower = []
    for k in range(7):
        tower.extend([-(2**k), 2**k])
    delta2_configs = []
    for sub in combinations(tower, 5):
        S = set(sub)
        if not (S & {-1, 1}):
            continue
        g_wide = sum(
            1
            for k in range(7)
            if len(S & {-2 * (2**k), -(2**k), 2**k, 2 * (2**k)}) >= 2
        )
        g_good = sum(1 for u, v in combinations(S, 2) if not is_bad(u, v))
        if (5 - g_wide) + g_good == 2:
            delta2_configs.append(S)

    unblocked = 0
    I_scan = set(range(-64, 65)) - {0}
    for S in delta2_configs:
        Q = I_scan - S
        all_ok = True
        for u, v in combinations(sorted(S), 2):
            if not is_bad(u, v) or can_in_pd(u, v, S):
                continue
            pair_ok = False
            for x in Q:
                ok_u = (not is_bad(u, x)) or can_in_pd(u, x, S)
                ok_v = (not is_bad(v, x)) or can_in_pd(v, x, S)
                if not (ok_u and ok_v):
                    continue
                B = {0, u, v, x}
                if is_bad(u, x):
                    B |= a_min(u, x)
                if is_bad(v, x):
                    B |= a_min(v, x)
                if not is_ap(B & Q):
                    continue
                if all(
                    can_in_pd(a, b, S)
                    for a, b in combinations(sorted(B - {0}), 2)
                    if is_bad(a, b) and not (a in S and b in S)
                ):
                    pair_ok = True
                    break
            if not pair_ok:
                all_ok = False
                break
        if all_ok:
            unblocked += 1
    return {
        "total_delta2_configs_tested": len(delta2_configs),
        "unblocked_under_lemma2_closure": unblocked,
    }


def verify_certificate(cert_path: Path) -> Dict[str, object]:
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    n25 = data["bosluk_h4_1_n25_c5_counterexample"]
    res_n25 = verify_family_from_z(12, 12, set(n25["C_shifted"]), n25["Z_shifted"])
    assert res_n25["G_size"] == 298 and res_n25["deficit"] == 2
    assert res_n25["Z_minus_R"] == 13 and res_n25["verified_pairs"] == 44253

    n33 = data["bosluk_h4_2_n33_global_milp"]
    res_n33 = verify_family_from_z(16, 16, set(n33["C_shifted"]), n33["optimal_Z_shifted"])
    assert res_n33["G_size"] == 524 and res_n33["deficit"] == 4
    assert res_n33["Z_minus_R"] == 11 and res_n33["verified_pairs"] == 137026
    assert n33["confs_ge_5_candidates"] == 17053
    assert n33["total_big_candidates"] == 20991
    assert n33["optimality_gap"] == 0.0

    audit_d2 = audit_single_comp_delta2_c5()
    assert audit_d2["total_delta2_configs_tested"] == 46
    assert audit_d2["unblocked_under_lemma2_closure"] == 0

    return {"n25_counterexample": res_n25, "n33_witness": res_n33, "delta2_audit": audit_d2}


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify EYLEM-64949 H4-1 & H4-2 witnesses.")
    parser.add_argument(
        "--cert",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "data" / "erdos272_eylem64949_h4_verified_witnesses.json",
    )
    args = parser.parse_args()
    t0 = time.time()
    out = verify_certificate(args.cert)
    out["verify_time_sec"] = round(time.time() - t0, 4)
    print("EYLEM64949_H4_VERIFY_PASS", json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
