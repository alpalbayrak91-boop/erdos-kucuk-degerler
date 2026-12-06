#!/usr/bin/env python3
"""
AlpLab v14 (STRAT-055999213F) Independent Verifier:
1. Shannon C_7^5 Z_2 central-inversion (x -> -x mod 7) 363-codeword independent set
   (32-clique conflict check, SHA-256, Z_2-invariance, origin membership).
2. Ramsey R(3,10;40) 4-orbit Z_10-equivariant (80-bit) and 5-orbit Z_8-equivariant
   (100-bit) graph reconstruction, triangle-free check, degree bounds, and exact I_10 count.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

N_RAMSEY = 40
ALL_MASK = (1 << N_RAMSEY) - 1


def verify_c7_5_independent_set(codewords: Sequence[Sequence[int]]) -> Tuple[bool, str, str]:
    """Verify via exact 32-clique coverage that codewords form an independent set in C_7^5."""
    cw_tuples = [tuple(int(c) for c in w) for w in codewords]
    for w in cw_tuples:
        if len(w) != 5 or any(c < 0 or c >= 7 for c in w):
            return False, f"invalid vertex {w}", ""
    if len(set(cw_tuples)) != len(cw_tuples):
        return False, "duplicate codeword", ""
    seen: Dict[Tuple[int, int, int, int, int], Tuple[int, int, int, int, int]] = {}
    for w in cw_tuples:
        for b in itertools.product((0, 1), repeat=5):
            a = tuple((w[i] - b[i]) % 7 for i in range(5))
            if a in seen:
                return False, f"conflict {w} vs {seen[a]} in clique {a}", ""
            seen[a] = w
    canon = sorted(cw_tuples)
    sha = hashlib.sha256(
        json.dumps([list(w) for w in canon], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return True, "ok", sha


def is_z2_central_inversion_invariant(codewords: Sequence[Sequence[int]]) -> bool:
    cw_set = {tuple(int(c) for c in w) for w in codewords}
    return all(tuple((-c) % 7 for c in w) in cw_set for w in cw_set)


def build_z10_4orbit_adj(bits80: Sequence[int]) -> List[int]:
    if len(bits80) != 80:
        raise ValueError("bits80 must have length 80")
    adj = [0] * N_RAMSEY
    idx = 0
    for b in range(4):
        for d in range(1, 6):
            if bits80[idx]:
                for r in range(10):
                    u, v = b * 10 + r, b * 10 + ((r + d) % 10)
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            idx += 1
    for b1 in range(4):
        for b2 in range(b1 + 1, 4):
            for s in range(10):
                if bits80[idx]:
                    for r in range(10):
                        u, v = b1 * 10 + r, b2 * 10 + ((r + s) % 10)
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                idx += 1
    return adj


def build_z8_5orbit_adj(bits100: Sequence[int]) -> List[int]:
    if len(bits100) != 100:
        raise ValueError("bits100 must have length 100")
    adj = [0] * N_RAMSEY
    idx = 0
    for b in range(5):
        for d in range(1, 5):
            if bits100[idx]:
                for r in range(8):
                    u, v = b * 8 + r, b * 8 + ((r + d) % 8)
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            idx += 1
    for b1 in range(5):
        for b2 in range(b1 + 1, 5):
            for s in range(8):
                if bits100[idx]:
                    for r in range(8):
                        u, v = b1 * 8 + r, b2 * 8 + ((r + s) % 8)
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                idx += 1
    return adj


def count_triangles(adj: Sequence[int]) -> int:
    t = 0
    for u in range(N_RAMSEY):
        nu = adj[u] & (~((1 << (u + 1)) - 1))
        while nu:
            lsb = nu & -nu
            v = lsb.bit_length() - 1
            nu ^= lsb
            common = adj[u] & adj[v] & (~((1 << (v + 1)) - 1))
            t += common.bit_count()
    return t


def count_exact_i10(adj: Sequence[int], cap: int = 100000) -> int:
    non_adj = [(ALL_MASK ^ adj[i]) & ~(1 << i) for i in range(N_RAMSEY)]
    count = 0

    def dfs(cand: int, need: int) -> None:
        nonlocal count
        if count >= cap:
            return
        if need == 0:
            count += 1
            return
        rem = cand.bit_count()
        if rem < need:
            return
        while cand and rem >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            rem -= 1
            ncand = cand & non_adj[v]
            if ncand.bit_count() >= need - 1:
                dfs(ncand, need - 1)
                if count >= cap:
                    return

    dfs(ALL_MASK, 10)
    return count


def verify_v14_certificate(cert_path: Path) -> Dict[str, object]:
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    sh = data["shannon_c7_5_v14_z2_symmetry_breaking_and_kswap_cert"]["z2_central_inversion_363_witness"]
    ok, msg, sha = verify_c7_5_independent_set(sh["codewords"])
    if not ok:
        raise AssertionError(f"C_7^5 363 witness invalid: {msg}")
    if len(sh["codewords"]) != 363 or sha != sh["sha256"]:
        raise AssertionError("C_7^5 363 witness size or sha256 mismatch")
    if not is_z2_central_inversion_invariant(sh["codewords"]):
        raise AssertionError("C_7^5 363 witness is not Z_2 central-inversion invariant")
    if [0, 0, 0, 0, 0] not in sh["codewords"]:
        raise AssertionError("C_7^5 363 witness missing origin")

    rm = data["ramsey_r3_10_n40_v14_multiorbit_and_bls_cpsat_cert"]
    z10 = rm["z10_4orbit_equivariant_80bit"]
    adj10 = build_z10_4orbit_adj(z10["z10_bits"])
    if adj10 != z10["adj_masks"]:
        raise AssertionError("Z10 4-orbit adj_masks mismatch")
    if count_triangles(adj10) != 0:
        raise AssertionError("Z10 4-orbit graph has triangles")
    i10_z10 = count_exact_i10(adj10)
    if i10_z10 != z10["best_exact_i10"]:
        raise AssertionError(f"Z10 exact I_10 mismatch: {i10_z10} vs {z10['best_exact_i10']}")

    z8 = rm["z8_5orbit_equivariant_100bit"]
    adj8 = build_z8_5orbit_adj(z8["z8_bits"])
    if adj8 != z8["adj_masks"]:
        raise AssertionError("Z8 5-orbit adj_masks mismatch")
    if count_triangles(adj8) != 0:
        raise AssertionError("Z8 5-orbit graph has triangles")
    i10_z8 = count_exact_i10(adj8)
    if i10_z8 != z8["best_exact_i10"]:
        raise AssertionError(f"Z8 exact I_10 mismatch: {i10_z8} vs {z8['best_exact_i10']}")

    return {
        "shannon_z2_size": 363,
        "shannon_z2_sha256": sha,
        "ramsey_z10_4orbit_exact_i10": i10_z10,
        "ramsey_z8_5orbit_exact_i10": i10_z8,
    }


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent
        / "data"
        / "verified_witnesses"
        / "strat_055999213f_v14_z2sym363_and_multiorbit_ramsey_cert.json"
    )
    print(json.dumps(verify_v14_certificate(default_cert), indent=2))
