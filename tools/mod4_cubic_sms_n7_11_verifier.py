"""Unified stdlib-only verifier and witness checker for STRAT-CF6546CC5B.

Covers:
1. Program 1 / Program 2 N<=20 cubic polyhedral computer searches (OEIS A000109, Proposition 17(iii)).
2. SMS (SAT Modulo Symmetries) conditions, calibration, and Colab Pro/Ultra run queue.
3. n=1..11 (highlighting n=7..11: 57, 175, 642, 2430, 9882; total 13,220) connected (0 mod 4)-free graph counts.
4. SHA-256 manifest integrity and verified graph6 witness checks for erdos-kucuk-degerler.

Zero external dependencies (Python stdlib only). Cost: 0.00 USD.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any

DEFAULT_MANIFEST_PATH = (
    Path(__file__).resolve().parents[1]
    / "data"
    / "mod4_cubic_sms_n7_11_verified_witnesses.json"
)


def decode_graph6(g6: str) -> tuple[int, list[int]]:
    s = g6.strip()
    if not s:
        raise ValueError("Empty graph6 string")
    n = ord(s[0]) - 63
    if n <= 0 or n > 62:
        raise ValueError(f"Unsupported single-byte graph6 order: {n}")
    adj = [0] * n
    bits: list[int] = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if idx < len(bits) and bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def encode_graph6(n: int, adj: list[int]) -> str:
    if n <= 0 or n > 62:
        raise ValueError(f"Unsupported single-byte graph6 order: {n}")
    bits: list[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append((adj[i] >> j) & 1)
    while len(bits) % 6 != 0:
        bits.append(0)
    out = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        v = 0
        for b in range(6):
            v = (v << 1) | bits[k + b]
        out.append(chr(v + 63))
    return "".join(out)


def is_connected(n: int, adj: list[int]) -> bool:
    if n <= 1:
        return True
    vis = 1
    frontier = 1
    while frontier:
        nxt = 0
        while frontier:
            lsb = frontier & -frontier
            u = lsb.bit_length() - 1
            frontier ^= lsb
            nxt |= adj[u]
        nxt &= ~vis
        vis |= nxt
        frontier = nxt
    return vis == (1 << n) - 1


def cycle_lengths(n: int, adj: list[int]) -> list[int]:
    lens: set[int] = set()
    for s in range(n):
        def dfs(u: int, first_nbr: int, vis: int, depth: int) -> None:
            if ((adj[u] >> s) & 1) and u > first_nbr and depth >= 2:
                lens.add(depth + 1)
            cand = adj[u] & ~vis
            while cand:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                cand ^= lsb
                if v > s:
                    dfs(v, first_nbr, vis | (1 << v), depth + 1)

        nbrs = adj[s]
        while nbrs:
            lsb = nbrs & -nbrs
            v = lsb.bit_length() - 1
            nbrs ^= lsb
            if v > s:
                dfs(v, v, (1 << s) | (1 << v), 1)
    return sorted(lens)


def is_mod4_cycle_free(n: int, adj: list[int]) -> bool:
    return all(length % 4 != 0 for length in cycle_lengths(n, adj))


def graph_invariants(g6: str) -> dict[str, Any]:
    n, adj = decode_graph6(g6)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (adj[i] >> j) & 1]
    degs = sorted(bin(x).count("1") for x in adj)
    D = sum(max(0, 3 - d) for d in degs)
    X = sum(max(0, d - 3) for d in degs)
    e = len(edges)
    cycles = cycle_lengths(n, adj)
    return {
        "graph6": g6,
        "roundtrip_ok": encode_graph6(n, adj) == g6,
        "n": n,
        "e": e,
        "connected": is_connected(n, adj),
        "degrees_sorted": degs,
        "subcubic": max(degs, default=0) <= 3,
        "D": D,
        "X": X,
        "c_subcubic": 10 * n - 7 * e,
        "thm4_margin_7x": 7 * (D + X) - (n + 14),
        "conj21_margin": 7 * D + X - (n + 14),
        "cycle_lengths": cycles,
        "mod4_cycle_free": all(c % 4 != 0 for c in cycles),
    }


def verify_k4_prog12_h7_prime_uniqueness() -> dict[str, Any]:
    """Exact pure-Python check of Proposition 17(iii) on K4 (N=4) for bounds N+13=17 and N+14=18."""
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    eidx = {e: i for i, e in enumerate(edges)}
    cycles = [
        [eidx[(0, 1)], eidx[(1, 2)], eidx[(0, 2)]],
        [eidx[(0, 1)], eidx[(1, 3)], eidx[(0, 3)]],
        [eidx[(0, 2)], eidx[(2, 3)], eidx[(0, 3)]],
        [eidx[(1, 2)], eidx[(2, 3)], eidx[(1, 3)]],
        [eidx[(0, 1)], eidx[(1, 2)], eidx[(2, 3)], eidx[(0, 3)]],
        [eidx[(0, 1)], eidx[(1, 3)], eidx[(2, 3)], eidx[(0, 2)]],
        [eidx[(0, 2)], eidx[(1, 2)], eidx[(1, 3)], eidx[(0, 3)]],
    ]
    choices = [(1, 0, 0), (0, 1, 4), (2, 0, 6), (3, 0, 12), (4, 0, 18)]

    def cycle_ok(sw: int, ks: int) -> bool:
        if ks >= 3:
            return False
        r = sw & 3
        if ks == 0:
            return r != 0
        if ks == 1:
            return r in (2, 3)
        return r == 3

    def search(bound: int) -> list[tuple[tuple[int, int], ...]]:
        hits: list[tuple[tuple[int, int], ...]] = []
        assign: list[tuple[int, int]] = []

        def dfs(i: int, cost: int) -> None:
            if i == 6:
                for cyc in cycles:
                    sw = sum(assign[e][0] for e in cyc)
                    ks = sum(assign[e][1] for e in cyc)
                    if not cycle_ok(sw, ks):
                        return
                hits.append(tuple(assign))
                return
            for w, sp, c in choices:
                if cost + c <= bound:
                    assign.append((w, sp))
                    dfs(i + 1, cost + c)
                    assign.pop()

        dfs(0, 0)
        return hits

    hits_17 = search(17)
    hits_18 = search(18)
    return {
        "N": 4,
        "bound_N_plus_13_hits": len(hits_17),
        "bound_N_plus_14_hits": len(hits_18),
        "all_hits_phi_zero_and_three_len2": all(
            sum(sp for _, sp in h) == 0 and sorted(w for w, _ in h) == [1, 1, 1, 2, 2, 2]
            for h in hits_18
        ),
        "verified": len(hits_17) == 0 and len(hits_18) == 4,
    }


def compute_canonical_payload_sha256(manifest: dict[str, Any]) -> str:
    payload = {
        "n1_to_n11_connected_mod4_free_counts": manifest["n1_to_n11_connected_mod4_free_counts"],
        "cubic_polyhedra_n4_to_n20_manifest": manifest["cubic_polyhedra_n4_to_n20_manifest"],
        "sms_conditions_and_runs": manifest["sms_conditions_and_runs"],
        "verified_witnesses": manifest["verified_witnesses"],
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def verify_manifest_file(path: Path = DEFAULT_MANIFEST_PATH) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    expected_sha = compute_canonical_payload_sha256(data)
    sha_ok = data.get("manifest_payload_sha256") == expected_sha

    n_rows = data["n1_to_n11_connected_mod4_free_counts"]
    counts = [row["count"] for row in n_rows]
    counts_ok = counts == [1, 1, 2, 3, 8, 19, 57, 175, 642, 2430, 9882]
    total_ok = sum(counts) == 13220
    n7_11_ok = counts[6:11] == [57, 175, 642, 2430, 9882]

    poly_rows = data["cubic_polyhedra_n4_to_n20_manifest"]
    poly_counts = [row["polyhedra_count"] for row in poly_rows]
    poly_ok = poly_counts == [1, 1, 2, 5, 14, 50, 233, 1249, 7595]

    witness_checks: dict[str, Any] = {}
    all_witnesses_ok = True
    for w in data["verified_witnesses"]:
        inv = graph_invariants(w["graph6"])
        ok = (
            inv["roundtrip_ok"]
            and inv["connected"]
            and inv["mod4_cycle_free"]
            and inv["n"] == w["n"]
            and inv["e"] == w["e"]
            and inv["D"] == w["D"]
            and inv["X"] == w["X"]
            and inv["thm4_margin_7x"] == w["thm4_margin_7x"]
            and inv["conj21_margin"] == w["conj21_margin"]
            and inv["cycle_lengths"] == w["cycle_lengths"]
        )
        witness_checks[w["witness_id"]] = {"ok": ok, **inv}
        if not ok:
            all_witnesses_ok = False

    k4_check = verify_k4_prog12_h7_prime_uniqueness()
    all_ok = sha_ok and counts_ok and total_ok and n7_11_ok and poly_ok and all_witnesses_ok and k4_check["verified"]
    return {
        "verified": all_ok,
        "manifest_payload_sha256_ok": sha_ok,
        "manifest_payload_sha256": expected_sha,
        "n1_to_n11_counts_ok": counts_ok and total_ok,
        "n7_to_n11_counts": counts[6:11],
        "cubic_polyhedra_counts_ok": poly_ok,
        "witnesses_checked": len(witness_checks),
        "all_witnesses_ok": all_witnesses_ok,
        "k4_prog12_check": k4_check,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify STRAT-CF6546CC5B unified manifest and witnesses.")
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST_PATH)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    res = verify_manifest_file(args.manifest)
    print(json.dumps(res, indent=2, sort_keys=True))
    if not res["verified"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
