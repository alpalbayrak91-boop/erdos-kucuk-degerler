#!/usr/bin/env python3
"""Zero-trust independent verifier for STRAT-1681FEC8C4 live Colab Pro/Ultra bundles.

Independently verifies:
  1. Shannon C_7^{\boxtimes 5} witnesses: pairwise non-adjacency across all C(n,2) pairs,
     all 16,807 32-clique box packings, canonical SHA-256, and Aut(C_7^5)-invariant
     sorted Lee-distance spectrum proving non-isomorphism to Polak-Schrijver 367.
  2. Ramsey R(3,10;40) witnesses: graph symmetry, looplessness, exact triangle count = 0,
     degree bounds 5 <= deg(v) <= 9, exact bitboard Bron-Kerbosch I_10 count, and SHA-256.
"""
from __future__ import annotations

import collections
import hashlib
import json
import pathlib
import sys
from typing import Any, Dict, List

REPO = pathlib.Path(__file__).resolve().parents[1]
SH_JSON = REPO / "data" / "verified_witnesses" / "strat_1681fec8c4_shannon_c7_5_colab_live.json"
SH_SHA = REPO / "data" / "verified_witnesses" / "strat_1681fec8c4_shannon_c7_5_colab_live.json.sha256"
RM_JSON = REPO / "data" / "verified_witnesses" / "strat_1681fec8c4_ramsey_r3_10_colab_live.json"
RM_SHA = REPO / "data" / "verified_witnesses" / "strat_1681fec8c4_ramsey_r3_10_colab_live.json.sha256"

PS367_LEE_SPECTRUM_SHA256_16 = "fb015645f59aa467"


def verify_sha256_sidecar(data_path: pathlib.Path, sha_path: pathlib.Path) -> str:
    actual = hashlib.sha256(data_path.read_bytes()).hexdigest()
    expected = sha_path.read_text(encoding="utf-8").strip().split()[0]
    if actual != expected:
        raise AssertionError(f"SHA-256 mismatch for {data_path.name}: {actual} != {expected}")
    return actual


def verify_shannon_codewords(codewords: List[List[int]]) -> Dict[str, Any]:
    n = len(codewords)
    seen = set()
    for c in codewords:
        if len(c) != 5 or any((not isinstance(x, int)) or x < 0 or x >= 7 for x in c):
            raise AssertionError(f"Invalid codeword: {c}")
        t = tuple(c)
        if t in seen:
            raise AssertionError(f"Duplicate codeword: {t}")
        seen.add(t)

    conflicts = 0
    spec = collections.Counter()
    for i in range(n):
        ci = codewords[i]
        for j in range(i + 1, n):
            cj = codewords[j]
            d = [min((ci[k] - cj[k]) % 7, (cj[k] - ci[k]) % 7) for k in range(5)]
            if max(d) <= 1:
                conflicts += 1
            spec[tuple(sorted(d))] += 1
    if conflicts != 0:
        raise AssertionError(f"Shannon C_7^5 conflicts detected: {conflicts}")

    # Check all 16,807 2x2x2x2x2 = 32-cliques
    clique_violations = 0
    for a0 in range(7):
        for a1 in range(7):
            for a2 in range(7):
                for a3 in range(7):
                    for a4 in range(7):
                        cnt = 0
                        for b in range(32):
                            v = (
                                (a0 + (b & 1)) % 7,
                                (a1 + ((b >> 1) & 1)) % 7,
                                (a2 + ((b >> 2) & 1)) % 7,
                                (a3 + ((b >> 3) & 1)) % 7,
                                (a4 + ((b >> 4) & 1)) % 7,
                            )
                            if v in seen:
                                cnt += 1
                                if cnt > 1:
                                    clique_violations += 1
                                    break
    if clique_violations != 0:
        raise AssertionError(f"32-clique violations: {clique_violations}")

    canon = sorted([int(x) for x in c] for c in codewords)
    sha = hashlib.sha256(json.dumps(canon, separators=(",", ":")).encode("utf-8")).hexdigest()
    spec_sha16 = hashlib.sha256(json.dumps(sorted(spec.items())).encode("utf-8")).hexdigest()[:16]
    z2_unpaired = sum(1 for c in seen if tuple((-x) % 7 for x in c) not in seen)
    return {
        "size": n,
        "conflicts": conflicts,
        "clique_violations": clique_violations,
        "sha256": sha,
        "lee_spectrum_sha256_16": spec_sha16,
        "non_isomorphic_to_ps367": spec_sha16 != PS367_LEE_SPECTRUM_SHA256_16,
        "z2_unpaired": z2_unpaired,
        "theta_lb": round(n ** 0.2, 8),
    }


def count_exact_i10(adj: List[int]) -> int:
    n = len(adj)
    all_mask = (1 << n) - 1
    non_adj = [((~adj[v]) & all_mask) & ~(1 << v) for v in range(n)]
    total = 0

    def dfs(cand: int, depth: int) -> None:
        nonlocal total
        need = 10 - depth
        if need == 0:
            total += 1
            return
        if cand.bit_count() < need:
            return
        if need == 1:
            total += cand.bit_count()
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & non_adj[v], depth + 1)

    dfs(all_mask, 0)
    return total


def verify_ramsey_graph(adj: List[int]) -> Dict[str, Any]:
    n = len(adj)
    if n != 40:
        raise AssertionError(f"Expected 40 vertices, got {n}")
    edges = []
    for u in range(n):
        if (adj[u] >> u) & 1:
            raise AssertionError(f"Self-loop at {u}")
        for v in range(u + 1, n):
            b1 = (adj[u] >> v) & 1
            b2 = (adj[v] >> u) & 1
            if b1 != b2:
                raise AssertionError(f"Asymmetric edge ({u},{v})")
            if b1:
                edges.append([u, v])
    triangles = 0
    for u in range(n):
        m = adj[u] >> (u + 1)
        v = u + 1
        while m:
            lsb = m & -m
            off = lsb.bit_length() - 1
            w = v + off
            common = adj[u] & adj[w] & (~((1 << (w + 1)) - 1))
            triangles += common.bit_count()
            m ^= lsb
    if triangles != 0:
        raise AssertionError(f"Triangles found: {triangles}")
    degs = [m.bit_count() for m in adj]
    min_deg, max_deg = min(degs), max(degs)
    if min_deg < 5 or max_deg > 9:
        raise AssertionError(f"Degree out of [5,9]: [{min_deg},{max_deg}]")
    exact_i10 = count_exact_i10(adj)
    raw = json.dumps({"n": n, "edges": edges}, separators=(",", ":"), sort_keys=True).encode("utf-8")
    sha = hashlib.sha256(raw).hexdigest()
    return {
        "n": n,
        "edges": len(edges),
        "min_deg": min_deg,
        "max_deg": max_deg,
        "triangles": triangles,
        "exact_I10": exact_i10,
        "is_ramsey_witness": (triangles == 0 and exact_i10 == 0),
        "sha256": sha,
    }


def verify_all() -> Dict[str, Any]:
    sh_file_sha = verify_sha256_sidecar(SH_JSON, SH_SHA)
    rm_file_sha = verify_sha256_sidecar(RM_JSON, RM_SHA)
    sh_data = json.loads(SH_JSON.read_text(encoding="utf-8"))
    rm_data = json.loads(RM_JSON.read_text(encoding="utf-8"))

    sh_best = verify_shannon_codewords(sh_data["witnesses"]["best_overall"]["codewords"])
    if sh_best["sha256"] != sh_data["witnesses"]["best_overall"]["sha256"]:
        raise AssertionError("Shannon best_overall SHA-256 mismatch")
    sh_nonps = verify_shannon_codewords(sh_data["witnesses"]["cpp_best_nonps"]["codewords"])
    if sh_nonps["sha256"] != sh_data["witnesses"]["cpp_best_nonps"]["sha256"]:
        raise AssertionError("Shannon cpp_best_nonps SHA-256 mismatch")

    rm_results = {}
    for key in ("seed_deg9_i10_21", "cpsat_cegar_best", "cpp_stage1_alt"):
        res = verify_ramsey_graph(rm_data["witnesses"][key]["adj_masks"])
        if res["sha256"] != rm_data["witnesses"][key]["sha256"]:
            raise AssertionError(f"Ramsey {key} SHA-256 mismatch")
        if res["exact_I10"] != rm_data["witnesses"][key]["exact_I10"]:
            raise AssertionError(f"Ramsey {key} exact_I10 mismatch")
        rm_results[key] = res

    return {
        "ok": True,
        "shannon_bundle_sha256": sh_file_sha,
        "ramsey_bundle_sha256": rm_file_sha,
        "shannon_best_overall": sh_best,
        "shannon_cpp_best_nonps": sh_nonps,
        "ramsey_verified": rm_results,
    }


if __name__ == "__main__":
    out = verify_all()
    print(json.dumps(out, indent=2, sort_keys=True))
