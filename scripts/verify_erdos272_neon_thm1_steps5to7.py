#!/usr/bin/env python3
"""Independent verifier for Neon Theorem 1 Steps 5-7 (Erdos 272) and Lean 4.36.0 proof hygiene."""
import hashlib
import math
import os
import re
import sys

LEAN_PATH = os.path.join(
    os.path.dirname(os.path.abspath(__file__)),
    "..", "formal", "Erdos272NeonThm1Steps5to7.lean",
)


def is_ap(seq):
    if not seq:
        return False
    vals = sorted(seq)
    if len(vals) <= 2:
        return True
    d = vals[1] - vals[0]
    return all(vals[i + 1] - vals[i] == d for i in range(len(vals) - 1))


def is_good(u, v):
    return v == -u or v == 2 * u or u == 2 * v


def amin_inter_q_is_ap(u, x, c_set):
    d = math.gcd(abs(u), abs(x))
    lo = min(0, u, x)
    hi = max(0, u, x)
    pts = [t for t in range(lo, hi + 1, d) if t != 0 and t not in c_set]
    return is_ap(pts)


def check_lean_hygiene():
    data = open(LEAN_PATH, "rb").read()
    digest = hashlib.sha256(data).hexdigest()
    text = data.decode("utf-8")
    # Strip block and line comments for keyword scan
    no_block = re.sub(r"/-.*?- /", "", text, flags=re.S)
    no_block = re.sub(r"/-.*?-\/", "", no_block, flags=re.S)
    code_lines = [line.split("--")[0] for line in no_block.splitlines()]
    code_only = "\n".join(code_lines)
    for forbidden in ("sorry", "admit", "native_decide"):
        assert forbidden not in code_only, f"Forbidden token found: {forbidden}"
    assert not re.search(r"^\s*axiom\b", code_only, flags=re.M), "Custom axiom found"
    assert chr(36) not in text, "Forbidden currency symbol found"
    return digest, len(data)


def check_exhaustive():
    total_tested = 0
    violations = 0
    for d0 in range(1, 21):
        for c in range(4, 9):
            c_set = {((-2) ** k) * d0 for k in range(c)}
            for m in (-4, -3, -1, -6, 2, 3, 5, 8, 12):
                assert m * d0 not in c_set
            c_list = list(c_set)
            for i in range(len(c_list)):
                for j in range(i + 1, len(c_list)):
                    assert not is_good(c_list[i], c_list[j])
            assert not amin_inter_q_is_ap(d0, -8 * d0, c_set)
            lim = max(200, 18 * d0)
            for x in range(-lim, lim + 1):
                if x == 0 or x in c_set:
                    continue
                total_tested += 1
                ok1 = is_good(d0, x) or amin_inter_q_is_ap(d0, x, c_set)
                if not ok1:
                    continue
                ok2 = is_good(-8 * d0, x) or amin_inter_q_is_ap(-8 * d0, x, c_set)
                if ok2:
                    violations += 1
    assert violations == 0, f"Found {violations} violations"
    return total_tested


def main():
    digest, nbytes = check_lean_hygiene()
    total_tested = check_exhaustive()
    print(f"[PASS] Lean hygiene: sha256={digest} bytes={nbytes} chr36=0")
    print(f"[PASS] Exhaustive Step 5-7 check: total_tested={total_tested} violations=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
