#!/usr/bin/env python3
"""KONU-12 Formal-Conjectures (Lean v4.33.1) PR Package Builder & Independent Verifier.

Package: PAKET-K12-FC-DM6-LEAN-PR-HAZIRLIK-20261206
Bridges `formal/Konu12AbmGemDeltaMatroidSoundness.lean` (commit 2edb77e2eb0f) into
`google-deepmind/formal-conjectures` (`leanprover/lean4:v4.33.1`):
  1. `FormalConjecturesForMathlib/LinearAlgebra/Matrix/Pfaffian.lean` (`Matrix.pfaffian`)
  2. `FormalConjecturesForMathlib/Order/AntichainBoundary.lean` (`Finset.IsAntichain`)
  3. `FormalConjectures/Arxiv/2612.05637/SmallestNonRepresentableDeltaMatroids.lean`
  4. `FormalConjectures/Arxiv/2612.03877/AntichainBoundary.lean`

Cost: 0.0000 USD. Pure Python 3 stdlib, zero chr(36).
"""

from __future__ import annotations

import hashlib
import itertools
import json
import pathlib
import re
from typing import Any

MASK_C1_25A = 459483256729241185
MASK_C2_25B = 459483256729276457
MASK_F7_27 = 461735056542959201

F7_WITNESS = [
    [0, 0, 1, 1, 1, 1],
    [0, 0, 1, 2, 3, 4],
    [6, 6, 0, 0, 1, 3],
    [6, 5, 0, 0, 5, 1],
    [6, 4, 6, 2, 0, 0],
    [6, 3, 4, 6, 0, 0],
]

EXPECTED_DEDEKIND_0_TO_4 = [2, 3, 6, 20, 168]
EXPECTED_ABM_ALL_0_TO_4 = [2, 2, 4, 11, 72]


def pfaffian_recursive(mat: list[list[int]]) -> int:
    """Exact recursive row-0 Laplace-Pfaffian matching `Matrix.pfaffian`."""
    n = len(mat)
    if n == 0:
        return 1
    if n % 2 == 1:
        return 0
    total = 0
    for k in range(n - 1):
        col = k + 1
        rem = [idx for idx in range(1, n) if idx != col]
        sub = [[mat[r][c] for c in rem] for r in rem]
        sign = -1 if (k % 2 == 1) else 1
        total += sign * mat[0][col] * pfaffian_recursive(sub)
    return total


def det_mod_prime(mat: list[list[int]], p: int) -> int:
    """Exact Gaussian elimination determinant modulo prime `p`."""
    n = len(mat)
    if n == 0:
        return 1
    a = [[x % p for x in row] for row in mat]
    det = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = (-det) % p
        val = a[col][col]
        det = (det * val) % p
        inv = pow(val, p - 2, p)
        for r in range(col + 1, n):
            fac = (a[r][col] * inv) % p
            if fac:
                for c in range(col, n):
                    a[r][c] = (a[r][c] - fac * a[col][c]) % p
    return det % p


def verify_even_dm6_pfaffian_spectrum() -> dict[str, Any]:
    """Verifies Cayley's identity, F7_27 witness, and GF(2,3,5) non-realizability."""
    for i in range(6):
        if F7_WITNESS[i][i] != 0:
            raise AssertionError("Diagonal must vanish")
        for j in range(6):
            if (F7_WITNESS[i][j] + F7_WITNESS[j][i]) % 7 != 0:
                raise AssertionError("Skew-symmetry mod 7 failed")

    realized_mask = 0
    for s in range(64):
        idxs = [i for i in range(6) if (s >> i) & 1]
        if len(idxs) % 2 != 0:
            continue
        sub = [[F7_WITNESS[r][c] for c in idxs] for r in idxs]
        d7 = det_mod_prime(sub, 7)
        pf7 = pfaffian_recursive(sub) % 7
        if d7 != (pf7 * pf7) % 7:
            raise AssertionError(f"Cayley det=pf^2 failed on {idxs}")
        if d7 != 0:
            realized_mask |= 1 << s

    if realized_mask != MASK_F7_27:
        raise AssertionError(f"Mask mismatch: {realized_mask} != {MASK_F7_27}")

    # Exhaustive tree-gauge search over prime fields p in {2, 3, 5} for MASK_F7_27:
    # Zero pairs: (0,1), (2,3), (4,5). Spanning tree {(0,2),(0,3),(0,4),(0,5),(1,2)} scaled to 1.
    small_prime_counts: dict[int, int] = {}
    for p in (2, 3, 5):
        nz = list(range(1, p))
        hits = 0
        # Remaining 7 nonzero upper entries: a13, a14, a15, a24, a25, a34, a35
        for a13, a14, a15, a24, a25 in itertools.product(nz, repeat=5):
            # {0,1,2,3} nonzero => pf(0,1,2,3) = -1*a13 + 1*1 = 1 - a13 != 0 mod p
            if (1 - a13) % p == 0:
                continue
            if (1 - a14) % p == 0 or (1 - a15) % p == 0:
                continue
            for a34 in nz:
                # {2,3,4,5} zero => -a24*a35 + a25*a34 = 0 => a35 = a25*a34 * inv(a24)
                inv_a24 = pow(a24, p - 2, p)
                a35 = (a25 * a34 * inv_a24) % p
                if a35 == 0:
                    continue
                mat = [
                    [0, 0, 1, 1, 1, 1],
                    [0, 0, 1, a13, a14, a15],
                    [p - 1, p - 1, 0, 0, a24, a25],
                    [p - 1, (-a13) % p, 0, 0, a34, a35],
                    [p - 1, (-a14) % p, (-a24) % p, (-a34) % p, 0, 0],
                    [p - 1, (-a15) % p, (-a25) % p, (-a35) % p, 0, 0],
                ]
                if pfaffian_recursive(mat) % p != 0:
                    continue
                ok = True
                for quad in itertools.combinations(range(6), 4):
                    if quad == (2, 3, 4, 5):
                        continue
                    sub = [[mat[r][c] for c in quad] for r in quad]
                    if pfaffian_recursive(sub) % p == 0:
                        ok = False
                        break
                if ok:
                    hits += 1
        small_prime_counts[p] = hits

    if small_prime_counts[2] != 0 or small_prime_counts[3] != 0 or small_prime_counts[5] != 0:
        raise AssertionError(f"Unexpected small-prime witness: {small_prime_counts}")

    return {
        "c1_feasible_even": sum((MASK_C1_25A >> s) & 1 for s in range(64) if bin(s).count("1") % 2 == 0),
        "c2_feasible_even": sum((MASK_C2_25B >> s) & 1 for s in range(64) if bin(s).count("1") % 2 == 0),
        "f7_feasible_even": sum((MASK_F7_27 >> s) & 1 for s in range(64) if bin(s).count("1") % 2 == 0),
        "f7_gauge_fixed_witness_counts": small_prime_counts,
    }


def verify_abm_cover_and_dummy_extension() -> dict[str, list[int]]:
    """Exhaustively checks cover-edge equivalence and dummy extension for n = 0..4."""
    dedekind_counts: list[int] = []
    abm_counts: list[int] = []

    def gen_mono(n: int) -> list[int]:
        if n == 0:
            return [0, 1]
        prev = gen_mono(n - 1)
        half = 1 << (n - 1)
        shift = 1 << half
        return [a | (b * shift) for a in prev for b in prev if (a & b) == a]

    for n in range(5):
        m_list = gen_mono(n)
        dedekind_counts.append(len(m_list))
        verts = list(range(1 << n))
        abm_n = 0
        for f_mask in m_list:
            min_t = [
                y for y in verts
                if ((f_mask >> y) & 1) == 1
                and all(((f_mask >> z) & 1) == 0 for z in verts if (z & y) == z and z != y)
            ]
            max_f = [
                x for x in verts
                if ((f_mask >> x) & 1) == 0
                and all(((f_mask >> z) & 1) == 1 for z in verts if (x & z) == x and z != x)
            ]
            boundary = set(min_t) | set(max_f)
            is_anti = not any(
                (u & v) == u and u != v for u in boundary for v in boundary
            )
            has_cov = any(
                (x & y) == x and bin(x ^ y).count("1") == 1
                for x in max_f for y in min_t
            )
            if is_anti != (not has_cov):
                raise AssertionError(f"Cover-edge equivalence failed at n={n}, mask={f_mask}")
            if is_anti:
                abm_n += 1

            # Dummy extension g(x, x_{n+1}) = f(x) in n+1 variables:
            g_mask = f_mask | (f_mask << (1 << n))
            v_ext = list(range(1 << (n + 1)))
            g_min_t = [
                y for y in v_ext
                if ((g_mask >> y) & 1) == 1
                and all(((g_mask >> z) & 1) == 0 for z in v_ext if (z & y) == z and z != y)
            ]
            g_max_f = [
                x for x in v_ext
                if ((g_mask >> x) & 1) == 0
                and all(((g_mask >> z) & 1) == 1 for z in v_ext if (x & z) == x and z != x)
            ]
            if any((x & y) == x and bin(x ^ y).count("1") == 1 for x in g_max_f for y in g_min_t):
                raise AssertionError(f"Dummy extension failed ABM at n={n}, mask={f_mask}")
        abm_counts.append(abm_n)

    if dedekind_counts != EXPECTED_DEDEKIND_0_TO_4:
        raise AssertionError(f"Dedekind mismatch: {dedekind_counts}")
    if abm_counts != EXPECTED_ABM_ALL_0_TO_4:
        raise AssertionError(f"ABM mismatch: {abm_counts}")
    return {"dedekind_0_to_4": dedekind_counts, "abm_0_to_4": abm_counts}


def audit_patch_bundle(patch_dir: pathlib.Path) -> dict[str, Any]:
    """Audits generated Formal-Conjectures v4.33.1 patch and PR description."""
    patch_file = patch_dir / "combined_k12_fc_dm6_abm_v4331.patch"
    pr_desc = patch_dir / "PR_DESCRIPTION_EN.md"
    if not patch_file.is_file() or not pr_desc.is_file():
        raise FileNotFoundError(f"Missing patch artifacts in {patch_dir}")

    patch_text = patch_file.read_text(encoding="utf-8")
    desc_text = pr_desc.read_text(encoding="utf-8")
    if chr(36) in patch_text or chr(36) in desc_text:
        raise AssertionError("chr(36) forbidden in patch bundle")

    required_paths = [
        "FormalConjecturesForMathlib/LinearAlgebra/Matrix/Pfaffian.lean",
        "FormalConjecturesForMathlib/Order/AntichainBoundary.lean",
        "FormalConjectures/Arxiv/2612.05637/SmallestNonRepresentableDeltaMatroids.lean",
        "FormalConjectures/Arxiv/2612.03877/AntichainBoundary.lean",
    ]
    for rel in required_paths:
        if rel not in patch_text:
            raise AssertionError(f"Missing {rel} in combined patch")

    required_theorems = [
        "def pfaffian",
        "theorem IsAlternating.det_eq_pfaffian_sq_six",
        "def Finset.IsAntichain",
        "theorem finset_isAntichain_boundaryFinset_iff_forall_not_covBy",
        "theorem even_n6_C2_pfaffian_obstruction",
        "theorem even_n6_C1_octahedron_pfaffian_obstruction",
        "theorem isABM_iff_forall_not_covBy",
        "theorem isABM_dummyExtension",
    ]
    for decl in required_theorems:
        if decl not in patch_text:
            raise AssertionError(f"Missing declaration {decl} in patch")

    # Ensure FCFM files contain zero sorry and zero decide:
    chunks = re.split(r"^diff --git ", patch_text, flags=re.M)
    for chunk in chunks:
        if "FormalConjecturesForMathlib/" in chunk and "new file mode" in chunk:
            added = "\n".join(
                line[1:] for line in chunk.splitlines()
                if line.startswith("+") and not line.startswith("+++")
            )
            no_comments = re.sub(r"/-.*?-/".replace("-", "-"), "", added, flags=re.S)
            no_comments = "\n".join(l.split("--")[0] for l in no_comments.splitlines())
            if "sorry" in no_comments:
                raise AssertionError("sorry found in FormalConjecturesForMathlib chunk")
            if "decide" in no_comments:
                raise AssertionError("decide found in FormalConjecturesForMathlib chunk")

    return {
        "patch_bytes": len(patch_text.encode("utf-8")),
        "patch_sha256": hashlib.sha256(patch_text.encode("utf-8")).hexdigest(),
        "pr_desc_sha256": hashlib.sha256(desc_text.encode("utf-8")).hexdigest(),
    }


def main() -> None:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    patch_dir = repo_root / "formal_conjectures_patches" / "konu12_dm6_abm_v4331"
    res = {
        "dm6": verify_even_dm6_pfaffian_spectrum(),
        "abm": verify_abm_cover_and_dummy_extension(),
        "bundle": audit_patch_bundle(patch_dir),
    }
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
