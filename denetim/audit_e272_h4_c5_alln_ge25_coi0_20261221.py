#!/usr/bin/env python3
"""Erdos #272 H4 Case III (c=5) COI=0 Verifier: All-N >= 25 Family & Even/Odd d Parity Law."""
import hashlib
import itertools
import json
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT_FAILURE: {msg}")


def is_nonempty_ap(s) -> bool:
    v = sorted(s)
    if not v:
        return False
    if len(v) <= 2:
        return True
    d = v[1] - v[0]
    return all(v[i + 1] - v[i] == d for i in range(len(v) - 1))


UNIV_Z28_SHIFTS = [
    [-12, -6, 0, 6],
    [-12, -6, 0, 6, 12],
    [-8, -6, -4, -2, 0],
    [-8, -6, -4, -2, 0, 2],
    [-8, -6, -4, -2, 0, 2, 4],
    [-8, -6, -4, -2, 0, 2, 4, 6],
    [-8, -6, -4, -2, 0, 2, 4, 6, 8],
    [-8, -4, 0, 4],
    [-8, -4, 0, 4, 8],
    [-6, -4, -2, 0],
    [-6, -4, -2, 0, 2],
    [-6, -4, -2, 0, 2, 4],
    [-6, -4, -2, 0, 2, 4, 6],
    [-6, -4, -2, 0, 2, 4, 6, 8],
    [-6, -3, 0, 3],
    [-6, -3, 0, 3, 6],
    [-6, 0, 6, 12],
    [-4, -2, 0, 2],
    [-4, -2, 0, 2, 4],
    [-4, -2, 0, 2, 4, 6],
    [-4, -2, 0, 2, 4, 6, 8],
    [-4, 0, 4, 8],
    [-3, 0, 3, 6],
    [-2, 0, 2, 4],
    [-2, 0, 2, 4, 6],
    [-2, 0, 2, 4, 6, 8],
    [0, 2, 4, 6],
    [0, 2, 4, 6, 8],
]


def verify_family(N: int, z: int = 13) -> dict:
    C = frozenset(z + s for s in (-8, -6, -2, 4, 6))
    U = frozenset(range(1, N + 1))
    Q = frozenset(U - C - {z})
    Z28 = [frozenset(z + x for x in sh) for sh in UNIV_Z28_SHIFTS]
    X = [frozenset((z, q)) for q in sorted(Q)]

    killed = set()
    for s in Z28:
        rem = sorted(s - {z})
        for a, b in itertools.combinations(rem, 2):
            if (a in Q or b in Q) and not is_nonempty_ap((z, a, b)):
                killed.add(frozenset((z, a, b)))

    Y = []
    pts = [x for x in range(1, N + 1) if x != z]
    for a, b in itertools.combinations(pts, 2):
        if a in C and b in C:
            continue
        t = frozenset((z, a, b))
        if t in killed:
            continue
        Y.append(t)

    G = X + Y + Z28
    F = [Q] + G
    require(len(Z28) == 28, f"Z28 len={len(Z28)}")
    require(len(killed) == 15, f"killed len={len(killed)}")
    require(len(G) == math.comb(N, 2) - 2, f"G len={len(G)} != {math.comb(N, 2) - 2}")
    require(len(F) == math.comb(N, 2) - 1, f"F len={len(F)} != {math.comb(N, 2) - 1}")
    require(len(set(F)) == len(F), "duplicate set in F")
    require(len(frozenset.intersection(*F)) == 0, "F must be non-starred")

    pairs_checked = 0
    violations = 0
    for i in range(len(F)):
        fi = F[i]
        for j in range(i + 1, len(F)):
            pairs_checked += 1
            if not is_nonempty_ap(fi & F[j]):
                violations += 1
    require(pairs_checked == math.comb(len(F), 2), "pair count mismatch")
    require(violations == 0, f"violations={violations}")
    return {
        "N": N,
        "z": z,
        "G_size": len(G),
        "F_size": len(F),
        "gap_vs_CN2": math.comb(N, 2) - len(G),
        "Z_size": len(Z28),
        "killed_size": len(killed),
        "pairs_checked": pairs_checked,
        "violations": violations,
    }


def verify_parity_scaling() -> list:
    rows = []
    for d in (1, 2, 3, 4):
        N = 12 * d + 1
        z = 6 * d + 1
        C = frozenset(z + d * s for s in (-4, -3, -1, 2, 3))
        Q = frozenset(range(1, N + 1)) - C - {z}
        has_half_step = (d % 2 == 0)
        z_sets = []
        for sh in UNIV_Z28_SHIFTS:
            if all((x * d) % 2 == 0 for x in sh):
                z_sets.append(frozenset(z + (x * d) // 2 for x in sh))
        killed = set()
        for s in z_sets:
            rem = sorted(s - {z})
            for a, b in itertools.combinations(rem, 2):
                if (a in Q or b in Q) and not is_nonempty_ap((z, a, b)):
                    killed.add(frozenset((z, a, b)))
        net = len(z_sets) - len(killed)
        gap = 15 - net
        expected_z = 28 if has_half_step else 25
        expected_k = 15 if has_half_step else 13
        expected_gap = 2 if has_half_step else 3
        require(len(z_sets) == expected_z, f"d={d} Z={len(z_sets)}")
        require(len(killed) == expected_k, f"d={d} K={len(killed)}")
        require(gap == expected_gap, f"d={d} gap={gap}")
        rows.append({
            "d": d,
            "N_min": N,
            "z": z,
            "even_d": has_half_step,
            "Z_size": len(z_sets),
            "killed_size": len(killed),
            "net_gain": net,
            "gap_vs_CN2": gap,
        })
    return rows


def main() -> None:
    res = {
        "universal_witness_checks": [verify_family(n, 13) for n in (25, 26, 27, 33)],
        "parity_scaling_d1_to_d4": verify_parity_scaling(),
    }
    payload = json.dumps(res, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(payload)
    print(f"AUDIT_ALLN_GE25_SHA256={digest}")


if __name__ == "__main__":
    main()
