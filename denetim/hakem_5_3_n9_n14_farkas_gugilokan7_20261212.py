#!/usr/bin/env python3
"""Self-contained pure-stdlib COI=0 Farkas verifier for ex_3(n; 5, 3) at n=10, 12, 14."""
import json
import os
import sys
from itertools import combinations

CERT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hakem_5_3_n9_n14_certs_gugilokan7_20261212.json")


def verify_farkas_case(n, U_edges, D, y_int):
    U_set = set((min(u, v), max(u, v)) for u, v in U_edges)
    cov_edges = [(i, j) for i, j in combinations(range(n), 2) if (i, j) not in U_set]
    edge_idx = {e: idx for idx, e in enumerate(cov_edges)}
    num_cov = len(cov_edges)
    if len(y_int) != num_cov + 1:
        return False, "bad y_int length"
    y_D = y_int[num_cov]
    dot_b = sum(y_int[:num_cov]) + y_D * D
    if dot_b >= 0:
        return False, f"y^T b = {dot_b} >= 0"
    for a, b in sorted(U_set):
        others = [v for v in range(n) if v != a and v != b]
        for x, y in combinations(others, 2):
            es = [
                (x, y),
                (min(a, x), max(a, x)),
                (min(a, y), max(a, y)),
                (min(b, x), max(b, x)),
                (min(b, y), max(b, y)),
            ]
            if all(e in edge_idx for e in es):
                val = sum(y_int[edge_idx[e]] for e in es) + y_D
                if val < 0:
                    return False, f"diamond col < 0 ({val})"
    for x, y, z in combinations(range(n), 3):
        es = [(x, y), (x, z), (y, z)]
        if all(e in edge_idx for e in es):
            val = sum(y_int[edge_idx[e]] for e in es)
            if val < 0:
                return False, f"triangle col < 0 ({val})"
    return True, f"y^T b={dot_b} < 0"


def main():
    certs = json.load(open(CERT_PATH, encoding="utf-8"))
    total = 0
    for n_str, block in certs["farkas_certificates"].items():
        n = int(n_str)
        for idx, c in enumerate(block["cases"], 1):
            ok, msg = verify_farkas_case(n, c["U_edges"], c["D"], c["y_int"])
            assert ok, f"FAILED n={n} case={idx}: {msg}"
            total += 1
            print(f"n={n} m>={block['m']} case {idx}/{len(block['cases'])} U={c['U_edges']}: OK ({msg})")
    print(f"ALL_{total}_FARKAS_CERTIFICATES_VERIFIED")


if __name__ == "__main__":
    main()
