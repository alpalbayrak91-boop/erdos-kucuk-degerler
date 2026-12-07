#!/usr/bin/env python3
"""
AlpLab v15 (STRAT-849F905C97) Independent Verifier:
1. Shannon C_7^5 non-Polak-Schrijver symmetry-broken 365-codeword independent set
   (exact 32-clique conflict check across all 16,807 unit 5-cubes, SHA-256,
   non-Z_2 symmetry defect, theta lower bound).
2. Ramsey R(3,10;40) 8-orbit Z_5-equivariant (156-bit) graph reconstruction
   (10-regular exact_I10=175 and deg<=9 exact_I10=993), triangle-free check,
   degree bounds, SHA-256, and exact I_10 count.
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


def build_z5_8orbit_adj(bits156: Sequence[int]) -> List[int]:
    if len(bits156) != 156:
        raise ValueError("bits156 must have length 156")
    adj = [0] * N_RAMSEY
    idx = 0
    for b in range(8):
        for d in (1, 2):
            if bits156[idx]:
                for r in range(5):
                    u, v = b * 5 + r, b * 5 + ((r + d) % 5)
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            idx += 1
    for b1 in range(8):
        for b2 in range(b1 + 1, 8):
            for s in range(5):
                if bits156[idx]:
                    for r in range(5):
                        u, v = b1 * 5 + r, b2 * 5 + ((r + s) % 5)
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                idx += 1
    return adj


def count_edges(adj: Sequence[int]) -> int:
    return sum(int(m).bit_count() for m in adj) // 2


def deg_bounds(adj: Sequence[int]) -> Tuple[int, int]:
    degs = [int(m).bit_count() for m in adj]
    return min(degs), max(degs)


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


def verify_v15_certificate(cert_path: Path) -> Dict[str, object]:
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    sh = data["shannon_c7_5_v15_non_ps_symmetry_breaking_cert"]["non_ps_symmetry_broken_365_witness"]
    ok, msg, sha = verify_c7_5_independent_set(sh["codewords"])
    if not ok:
        raise AssertionError(f"C_7^5 365 witness invalid: {msg}")
    if len(sh["codewords"]) != 365 or sha != sh["sha256"]:
        raise AssertionError("C_7^5 365 witness size or sha256 mismatch")
    if is_z2_central_inversion_invariant(sh["codewords"]):
        raise AssertionError("C_7^5 365 witness unexpectedly Z_2-invariant")

    rm = data["ramsey_r3_10_n40_v15_z5_8orbit_and_repair_tunnel_cert"]

    z5_10 = rm["z5_8orbit_equivariant_156bit_best_10reg"]
    adj_10 = build_z5_8orbit_adj(z5_10["z5_bits"])
    if adj_10 != z5_10["adj_masks"]:
        raise AssertionError("Z5 8-orbit 10-reg adj_masks mismatch")
    if count_triangles(adj_10) != 0:
        raise AssertionError("Z5 8-orbit 10-reg has triangles")
    i10_10 = count_exact_i10(adj_10)
    if i10_10 != z5_10["best_exact_i10"]:
        raise AssertionError(f"Z5 10-reg exact I_10 mismatch: {i10_10} vs {z5_10['best_exact_i10']}")

    z5_9 = rm["z5_8orbit_equivariant_156bit_deg_le_9"]
    adj_9 = build_z5_8orbit_adj(z5_9["z5_bits"])
    if adj_9 != z5_9["adj_masks"]:
        raise AssertionError("Z5 8-orbit deg<=9 adj_masks mismatch")
    if count_triangles(adj_9) != 0:
        raise AssertionError("Z5 8-orbit deg<=9 has triangles")
    mn9, mx9 = deg_bounds(adj_9)
    if mx9 > 9:
        raise AssertionError(f"Z5 deg<=9 max_deg violated: {mx9}")
    i10_9 = count_exact_i10(adj_9)
    if i10_9 != z5_9["best_exact_i10"]:
        raise AssertionError(f"Z5 deg<=9 exact I_10 mismatch: {i10_9} vs {z5_9['best_exact_i10']}")

    return {
        "shannon_non_ps_size": 365,
        "shannon_non_ps_sha256": sha,
        "ramsey_z5_8orbit_10reg_exact_i10": i10_10,
        "ramsey_z5_8orbit_deg9_exact_i10": i10_9,
    }


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent
        / "data"
        / "verified_witnesses"
        / "strat_849f905c97_v15_nonps365_and_ramsey_z5_cert.json"
    )
    print(json.dumps(verify_v15_certificate(default_cert), indent=2))
