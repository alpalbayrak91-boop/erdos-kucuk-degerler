#!/usr/bin/env python3
"""Zero-trust independent verifier for STRAT-4AA0B76925 v23 (alchengtang7)
Live Colab Pro/Ultra L4 GPU bundles.
"""
from __future__ import annotations

import collections
import hashlib
import json
import pathlib
from typing import Any, Dict, List

REPO = pathlib.Path(__file__).resolve().parents[1]
SH_JSON = REPO / "data" / "verified_witnesses" / "strat_4aa0b76925_v23_shannon_c7_5_colab_live.json"
SH_SHA = REPO / "data" / "verified_witnesses" / "strat_4aa0b76925_v23_shannon_c7_5_colab_live.json.sha256"
RM_JSON = REPO / "data" / "verified_witnesses" / "strat_4aa0b76925_v23_ramsey_r3_10_colab_live.json"
RM_SHA = REPO / "data" / "verified_witnesses" / "strat_4aa0b76925_v23_ramsey_r3_10_colab_live.json.sha256"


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
        raise AssertionError(f"Shannon C_7^5 conflicts: {conflicts}")

    box_counts = [0] * (7 ** 5)
    for c in codewords:
        c0, c1, c2, c3, c4 = c
        for d0 in (0, 6):
            b0 = ((c0 + d0) % 7) * 2401
            for d1 in (0, 6):
                b1 = b0 + ((c1 + d1) % 7) * 343
                for d2 in (0, 6):
                    b2 = b1 + ((c2 + d2) % 7) * 49
                    for d3 in (0, 6):
                        b3 = b2 + ((c3 + d3) % 7) * 7
                        for d4 in (0, 6):
                            box_counts[b3 + ((c4 + d4) % 7)] += 1
    clique_violations = sum(1 for x in box_counts if x > 1)
    if clique_violations != 0:
        raise AssertionError(f"32-clique violations: {clique_violations}")

    norm = sorted([list(map(int, c)) for c in codewords])
    canon_sha = hashlib.sha256(json.dumps(norm, separators=(",", ":")).encode("utf-8")).hexdigest()
    spec_str = json.dumps([[list(k), int(v)] for k, v in sorted(spec.items())], separators=(",", ":"))
    spec_sha16 = hashlib.sha256(spec_str.encode("utf-8")).hexdigest()[:16]
    return {
        "size": n,
        "theta_lb": round(n ** (1.0 / 5.0), 8),
        "conflicts": 0,
        "clique_violations": 0,
        "sha256": canon_sha,
        "lee_spectrum_sha256_16": spec_sha16,
    }


def verify_z5_invariance(codewords: List[List[int]]) -> bool:
    s = {tuple(c) for c in codewords}
    return all((c[1], c[2], c[3], c[4], c[0]) in s for c in s)


def verify_z7_invariance(codewords: List[List[int]], a: List[int]) -> bool:
    s = {tuple(c) for c in codewords}
    return all(tuple((c[k] + a[k]) % 7 for k in range(5)) in s for c in s)


def verify_ramsey_40(adj_masks: List[int]) -> Dict[str, Any]:
    n = len(adj_masks)
    if n != 40:
        raise AssertionError(f"Expected n=40, got {n}")
    for i in range(n):
        if (adj_masks[i] >> i) & 1:
            raise AssertionError(f"Self-loop at {i}")
        for j in range(i + 1, n):
            if ((adj_masks[i] >> j) & 1) != ((adj_masks[j] >> i) & 1):
                raise AssertionError(f"Asymmetric edge ({i},{j})")
    degs = [m.bit_count() for m in adj_masks]
    tri = 0
    for u in range(n):
        nu = adj_masks[u]
        for v in range(u + 1, n):
            if (nu >> v) & 1:
                tri += ((nu & adj_masks[v]) >> (v + 1)).bit_count()
    if tri != 0:
        raise AssertionError(f"Triangles detected: {tri}")
    if min(degs) < 4 or max(degs) > 9:
        raise AssertionError(f"Degree outside necessary [4,9]: [{min(degs)}, {max(degs)}]")
    full = (1 << n) - 1
    non_adj = [((~adj_masks[v]) & full) & ~(1 << v) for v in range(n)]
    i10_count = 0

    def dfs(cand: int, depth: int) -> None:
        nonlocal i10_count
        need = 10 - depth
        if cand.bit_count() < need:
            return
        if need == 0:
            i10_count += 1
            return
        if need == 1:
            i10_count += cand.bit_count()
            return
        c = cand
        while c.bit_count() >= need:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            dfs(c & non_adj[v], depth + 1)

    dfs(full, 0)
    sha = hashlib.sha256(json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "n": n,
        "edges": sum(degs) // 2,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": 0,
        "exact_I10": i10_count,
        "is_ramsey_witness": (i10_count == 0),
        "sha256": sha,
    }


def run_all() -> Dict[str, Any]:
    sh_sha = verify_sha256_sidecar(SH_JSON, SH_SHA)
    rm_sha = verify_sha256_sidecar(RM_JSON, RM_SHA)
    sh = json.loads(SH_JSON.read_text(encoding="utf-8"))
    rm = json.loads(RM_JSON.read_text(encoding="utf-8"))

    z5_w = sh["z5_cyclic_shift_stage"]["best_witness"]
    z5_ver = verify_shannon_codewords(z5_w["codewords"])
    if not verify_z5_invariance(z5_w["codewords"]):
        raise AssertionError("Z_5 witness is not Z_5 cyclic-shift invariant!")
    if z5_ver["sha256"] != z5_w["sha256"]:
        raise AssertionError("Z_5 sha256 mismatch")

    z7_w = sh["z7_14class_translation_stage"]["best_witness"]
    z7_ver = verify_shannon_codewords(z7_w["codewords"])
    if not verify_z7_invariance(z7_w["codewords"], z7_w["translation_a"]):
        raise AssertionError("Z_7 witness is not Z_7 translation invariant!")
    if z7_ver["sha256"] != z7_w["sha256"]:
        raise AssertionError("Z_7 sha256 mismatch")

    rm_w = rm["best_witness"]
    rm_ver = verify_ramsey_40(rm_w["adj_masks"])
    if rm_ver["exact_I10"] != rm_w["exact_I10"] or rm_ver["sha256"] != rm_w["sha256"]:
        raise AssertionError("Ramsey witness mismatch")

    return {
        "ok": True,
        "paket": "STRAT-4AA0B76925",
        "version": "v23_alchengtang7",
        "shannon_bundle_sha256": sh_sha,
        "ramsey_bundle_sha256": rm_sha,
        "z5_verified": z5_ver,
        "z7_verified": z7_ver,
        "ramsey_verified": rm_ver,
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2))
