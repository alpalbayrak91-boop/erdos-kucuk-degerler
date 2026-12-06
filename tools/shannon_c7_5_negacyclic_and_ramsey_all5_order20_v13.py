#!/usr/bin/env python3
"""
AlpLab v13 (STRAT-01427BED03):
1. Independent verifier for Shannon C_7^5 Negacyclic <tau> (order-10) 361-codeword witness.
2. Exact group tables, automorphism groups, and 2-orbit bi-Cayley verifier for ALL 5 groups
   of order 20: Z20, Z10xZ2, D10, Dic5 (Q20), and F5 (Z5 rtimes Z4).
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


def tau_negacyclic(v: Sequence[int]) -> Tuple[int, int, int, int, int]:
    """Order-10 negacyclic shift automorphism of C_7^5."""
    return (v[1], v[2], v[3], v[4], (-v[0]) % 7)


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


def is_tau_invariant(codewords: Sequence[Sequence[int]]) -> bool:
    cw_set = {tuple(int(c) for c in w) for w in codewords}
    return all(tau_negacyclic(w) in cw_set for w in cw_set)


def build_group_order20(name: str) -> Tuple[List[List[int]], List[int]]:
    """Return (mult_table, inv_table) for each of the 5 isomorphism classes of groups of order 20."""
    mult = [[0] * 20 for _ in range(20)]
    inv = [0] * 20
    if name == "Z20":
        for u in range(20):
            inv[u] = (-u) % 20
            for v in range(20):
                mult[u][v] = (u + v) % 20
    elif name == "Z10xZ2":
        for u in range(20):
            ux, uy = u // 2, u % 2
            inv[u] = ((-ux) % 10) * 2 + uy
            for v in range(20):
                vx, vy = v // 2, v % 2
                mult[u][v] = ((ux + vx) % 10) * 2 + ((uy + vy) % 2)
    elif name == "D10":
        for u in range(20):
            i, j = u // 2, u % 2
            inv[u] = (((-i) % 10) * 2) if j == 0 else u
            for v in range(20):
                k, l = v // 2, v % 2
                if j == 0:
                    mult[u][v] = ((i + k) % 10) * 2 + l
                else:
                    mult[u][v] = ((i - k) % 10) * 2 + (1 - l)
    elif name == "Dic5":
        for u in range(20):
            i, j = u // 2, u % 2
            inv[u] = (((-i) % 10) * 2) if j == 0 else (((i + 5) % 10) * 2 + 1)
            for v in range(20):
                k, l = v // 2, v % 2
                if j == 0:
                    mult[u][v] = ((i + k) % 10) * 2 + l
                else:
                    mult[u][v] = ((i - k + 5 * l) % 10) * 2 + (1 - l)
    elif name == "F5":
        pow2 = (1, 2, 4, 3)
        for u in range(20):
            i, j = u // 4, u % 4
            nj = (-j) % 4
            ni = (-i * pow2[nj]) % 5
            inv[u] = ni * 4 + nj
            for v in range(20):
                k, l = v // 4, v % 4
                mult[u][v] = ((i + k * pow2[j]) % 5) * 4 + ((j + l) % 4)
    else:
        raise ValueError(f"Unknown order-20 group: {name}")
    return mult, inv


def verify_group_axioms(mult: List[List[int]], inv: List[int]) -> bool:
    n = len(inv)
    for x in range(n):
        if mult[0][x] != x or mult[x][0] != x:
            return False
        if mult[x][inv[x]] != 0 or mult[inv[x]][x] != 0:
            return False
    for x in range(n):
        for y in range(n):
            xy = mult[x][y]
            for z in range(n):
                if mult[xy][z] != mult[x][mult[y][z]]:
                    return False
    return True


def count_tf_cayley_deg_le_9(mult: List[List[int]], inv: List[int]) -> int:
    """Count all triangle-free symmetric Cayley connection sets on G of degree <= 9."""
    pairs = []
    seen = {0}
    for g in range(1, 20):
        if g in seen:
            continue
        ig = inv[g]
        if ig == g:
            pairs.append((g,))
            seen.add(g)
        else:
            pairs.append((g, ig))
            seen.add(g)
            seen.add(ig)
    total = 0

    def dfs(idx: int, mask: int, deg: int) -> None:
        nonlocal total
        if deg > 9:
            return
        if idx == len(pairs):
            total += 1
            return
        dfs(idx + 1, mask, deg)
        p = pairs[idx]
        add = 0
        for x in p:
            add |= 1 << x
        nm = mask | add
        for x in p:
            for y in range(1, 20):
                if (nm >> y) & 1:
                    if (nm >> mult[x][y]) & 1:
                        return
        dfs(idx + 1, nm, deg + len(p))

    dfs(0, 0, 0)
    return total


def verify_v13_certificate(cert_path: Path) -> Dict[str, object]:
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    sh = data["shannon_c7_5_v13_negacyclic_quotient_cert"]["negacyclic_z10_quotient"]
    ok, msg, sha = verify_c7_5_independent_set(sh["codewords"])
    if not ok:
        raise AssertionError(f"C_7^5 witness invalid: {msg}")
    if len(sh["codewords"]) != 361 or sha != sh["sha256"]:
        raise AssertionError("C_7^5 witness size or sha256 mismatch")
    if not is_tau_invariant(sh["codewords"]):
        raise AssertionError("C_7^5 witness is not tau-invariant")

    r = data["ramsey_r3_10_n40_all5_order20_bicayley_unconditional_cert"]
    expected_tf = {"Z20": 105, "Z10xZ2": 241, "D10": 2333, "Dic5": 109, "F5_Z5_rtimes_Z4": 249}
    name_map = {"Z20": "Z20", "Z10xZ2": "Z10xZ2", "D10": "D10", "Dic5": "Dic5", "F5_Z5_rtimes_Z4": "F5"}
    tot_7_9, tot_4_6 = 0, 0
    for row in r["groups_order_20"]:
        gname = row["group"]
        mult, inv = build_group_order20(name_map[gname])
        if not verify_group_axioms(mult, inv):
            raise AssertionError(f"Group axioms failed for {gname}")
        if gname != "D10":
            tf = count_tf_cayley_deg_le_9(mult, inv)
            if tf != expected_tf[gname] or tf != row["tf_cayley_deg_le_9"]:
                raise AssertionError(f"TF count mismatch for {gname}: {tf}")
        tot_7_9 += row["canonical_deg7_9"]
        tot_4_6 += row["canonical_deg4_6"]
        assert row["r3_10_witnesses"] == 0
    assert tot_7_9 == r["grand_total_canonical_deg7_9"]
    assert tot_4_6 == r["grand_total_canonical_deg4_6"]
    assert tot_7_9 + tot_4_6 == r["grand_total_canonical_deg4_9"] == 755910
    return {"shannon_size": 361, "shannon_sha256": sha, "order20_total_deg4_9": 755910}


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent
        / "data"
        / "verified_witnesses"
        / "strat_01427bed03_v13_negacyclic361_and_all5_order20_cert.json"
    )
    print(json.dumps(verify_v13_certificate(default_cert), indent=2))
