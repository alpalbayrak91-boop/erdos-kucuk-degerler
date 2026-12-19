#!/usr/bin/env python3
"""Clean-room independent verifier for Erdos #805 Asymmetric LR(8->K3, 9->I3) catalog, spectrum, and witnesses.

Hygiene: Zero `assert` statements (100% active under `python3 -O`), zero ASCII-36 bytes.
"""
from __future__ import annotations

import ast
import itertools
import json
import math
from pathlib import Path
from typing import Any


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def parse_graph6(g6: str) -> tuple[int, list[int]]:
    n = ord(g6[0]) - 63
    _require(0 <= n <= 62, f"Unsupported graph6 order header in {g6!r}")
    adj = [0] * n
    idx = 1
    bit = -1
    cur = 0
    for j in range(1, n):
        for i in range(j):
            if bit < 0:
                cur = (ord(g6[idx]) - 63) if idx < len(g6) else 0
                idx += 1
                bit = 5
            if (cur >> bit) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            bit -= 1
    return n, adj


def check_simple_and_edges(n: int, adj: list[int]) -> tuple[int, list[int]]:
    _require(len(adj) == n, f"Expected {n} rows, got {len(adj)}")
    all_mask = (1 << n) - 1
    degs: list[int] = []
    for u in range(n):
        row = adj[u]
        _require((row & ~all_mask) == 0, f"Out-of-range bits in row {u}")
        _require(((row >> u) & 1) == 0, f"Self-loop at vertex {u}")
        for v in range(n):
            _require(((row >> v) & 1) == ((adj[v] >> u) & 1), f"Asymmetry at ({u}, {v})")
        degs.append(row.bit_count())
    return sum(degs) // 2, sorted(degs)


def mask_has_k3(adj: list[int], mask: int) -> bool:
    rem = mask
    while rem:
        lsb = rem & -rem
        u = lsb.bit_length() - 1
        rem ^= lsb
        nbrs = adj[u] & rem
        t = nbrs
        while t:
            lsb2 = t & -t
            v = lsb2.bit_length() - 1
            t ^= lsb2
            if adj[v] & t:
                return True
    return False


def complement_adj(n: int, adj: list[int]) -> list[int]:
    all_mask = (1 << n) - 1
    return [(~adj[u]) & all_mask & ~(1 << u) for u in range(n)]


def clique_number_le_5(n: int, adj: list[int]) -> int:
    best = 1 if n >= 1 else 0
    for r in (2, 3, 4, 5, 6):
        if r > n:
            break
        found = False
        for comb in itertools.combinations(range(n), r):
            ok = True
            for i in range(r):
                u = comb[i]
                for j in range(i + 1, r):
                    if not ((adj[u] >> comb[j]) & 1):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                found = True
                break
        if found:
            best = r
        else:
            break
    return best


def count_k3_free_m_subsets(n: int, adj: list[int], m: int) -> int:
    bad = 0
    for comb in itertools.combinations(range(n), m):
        mask = 0
        for v in comb:
            mask |= 1 << v
        if not mask_has_k3(adj, mask):
            bad += 1
    return bad


def count_one_vertex_extensions(
    n: int,
    adj: list[int],
    m_k3: int,
    m_i3: int,
    forbid_k: int | None = None,
    forbid_i: int | None = None,
) -> int:
    all_mask = (1 << n) - 1
    cadj = complement_adj(n, adj)
    tf_sub: list[int] = []
    for comb in itertools.combinations(range(n), m_k3 - 1):
        m = 0
        for v in comb:
            m |= 1 << v
        if not mask_has_k3(adj, m):
            tf_sub.append(m)
    if_sub: list[int] = []
    for comb in itertools.combinations(range(n), m_i3 - 1):
        m = 0
        for v in comb:
            m |= 1 << v
        if not mask_has_k3(cadj, m):
            if_sub.append(m)

    def has_edge_in_mask(g_adj: list[int], m: int) -> bool:
        rem = m
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            rem ^= lsb
            if g_adj[u] & rem:
                return True
        return False

    def has_clique_of_size(g_adj: list[int], m: int, r: int) -> bool:
        verts = [i for i in range(n) if (m >> i) & 1]
        if len(verts) < r:
            return False
        for comb in itertools.combinations(verts, r):
            ok = True
            for i in range(r):
                u = comb[i]
                for j in range(i + 1, r):
                    if not ((g_adj[u] >> comb[j]) & 1):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return True
        return False

    valid = 0
    for ext in range(1 << n):
        ok = True
        for s_tf in tf_sub:
            if not has_edge_in_mask(adj, ext & s_tf):
                ok = False
                break
        if not ok:
            continue
        next_mask = (~ext) & all_mask
        for s_if in if_sub:
            if not has_edge_in_mask(cadj, next_mask & s_if):
                ok = False
                break
        if not ok:
            continue
        if forbid_k is not None and has_clique_of_size(adj, ext, forbid_k - 1):
            continue
        if forbid_i is not None and has_clique_of_size(cadj, next_mask, forbid_i - 1):
            continue
        valid += 1
    return valid


def burnside_small_orders_exact(max_n: int = 7) -> dict[str, list[int]]:
    """Independent clean-room Burnside / exhaustive small-order check for d = 1..7."""
    res: dict[str, list[int]] = {
        "A000088": [],
        "Cat55": [],
        "CatStar": [],
        "MCat": [],
        "MCatStar": [],
        "Sub3_7": [],
    }
    for n in range(1, max_n + 1):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        num_e = len(pairs)
        perms = list(itertools.permutations(range(n)))
        seen: set[int] = set()
        c_all = c_cat55 = c_catstar = c_mcat = c_mcatstar = c_sub37 = 0
        for gmask in range(1 << num_e):
            if gmask in seen:
                continue
            adj = [0] * n
            for idx, (u, v) in enumerate(pairs):
                if (gmask >> idx) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            for p in perms:
                pm = 0
                for idx, (u, v) in enumerate(pairs):
                    pu, pv = p[u], p[v]
                    if (adj[u] >> v) & 1:
                        a, b = (pu, pv) if pu < pv else (pv, pu)
                        pidx = pairs.index((a, b))
                        pm |= 1 << pidx
                seen.add(pm)
            cadj = complement_adj(n, adj)
            om = clique_number_le_5(n, adj)
            al = clique_number_le_5(n, cadj)
            tf7 = count_k3_free_m_subsets(n, adj, 7) if n >= 7 else 0
            c_all += 1
            if om <= 4 and al <= 4:
                c_cat55 += 1
            if om <= 4 and al <= 3:
                c_catstar += 1
            if om <= 5 and al <= 3 and tf7 == 0:
                c_mcat += 1
            if om <= 4 and al <= 3 and tf7 == 0:
                c_mcatstar += 1
            if om <= 3 and al <= 3 and tf7 == 0:
                c_sub37 += 1
        res["A000088"].append(c_all)
        res["Cat55"].append(c_cat55)
        res["CatStar"].append(c_catstar)
        res["MCat"].append(c_mcat)
        res["MCatStar"].append(c_mcatstar)
        res["Sub3_7"].append(c_sub37)
    return res


def verify_package(repo_root: Path | None = None) -> dict[str, Any]:
    if repo_root is None:
        repo_root = Path(__file__).resolve().parent.parent
    json_path = repo_root / "data" / "erdos805_asym89_s10_and_w17_20261219.json"
    lean_path = repo_root / "formal" / "Erdos805Asym89CatalogAndExtinction20261219.lean"
    _require(json_path.exists(), f"Missing JSON data file: {json_path}")
    _require(lean_path.exists(), f"Missing Lean proof file: {lean_path}")

    data = json.loads(json_path.read_text(encoding="utf-8"))
    seqs = data["sequences_d1_to_10"]

    # 1. Verify Asymmetric Disjoint-Error Duality identities for d = 8, 9, 10
    for idx, d in enumerate((8, 9, 10)):
        a88 = seqs["A000088_1_10"][d - 1]
        tf8 = seqs["TF8_unlabeled_1_10"][d - 1]
        tf9 = seqs["TF9_unlabeled_1_10"][d - 1]
        u83 = seqs["U83_unlabeled_1_10"][d - 1]
        asym = seqs["Asym89_nonvacuous_1_10"][d - 1]
        _require(u83 == a88 - 2 * tf8, f"U83 duality mismatch at d={d}")
        _require(asym == a88 - tf8 - tf9, f"Asym89 duality mismatch at d={d}")

        total_lab = 1 << (d * (d - 1) // 2)
        tf8_lab = seqs["TF8_labeled_8_10"][idx]
        tf9_lab = 0 if d == 8 else seqs["TF9_labeled_9_10"][d - 9]
        l83_lab = seqs["L83_labeled_8_10"][idx]
        asym_lab = seqs["Asym89_labeled_8_10"][idx]
        _require(l83_lab == total_lab - 2 * tf8_lab, f"L83 labeled duality mismatch at d={d}")
        _require(asym_lab == total_lab - tf8_lab - tf9_lab, f"Asym89 labeled duality mismatch at d={d}")

    # 2. Verify catalog inclusions for all d = 1..10
    for i in range(10):
        _require(
            seqs["Sub3_7_complete_1_13"][i]
            <= seqs["MCatStar_K5I4free_LR79_1_10"][i]
            <= seqs["CatStar_1_10"][i]
            <= seqs["Cat55_1_10"][i]
            <= seqs["Asym89_vacuous_1_10"][i]
            <= seqs["A000088_1_10"][i],
            f"Hierarchy violation at d={i + 1}",
        )
        _require(
            seqs["MCatStar_K5I4free_LR79_1_10"][i] <= seqs["MCat_K6I4free_LR79_1_10"][i],
            f"MCatStar <= MCat violation at d={i + 1}",
        )

    # 3. Verify 45-bin S_10 2-transversal spectrum identities and 4-gap structure
    spec = data["tf8_lab_10_spectrum_45bins"]
    pos_bins = {int(k): int(v) for k, v in spec["positive_bins"].items()}
    zero_bins = [int(z) for z in spec["zero_bins"]]
    _require(len(pos_bins) == 16 and len(zero_bins) == 29, "Expected 16 positive and 29 zero bins")
    _require(sorted(list(pos_bins.keys()) + zero_bins) == list(range(1, 46)), "Bins must partition 1..45")
    sum_ck = sum(pos_bins.values())
    _require(sum_ck == 8375673910430, f"Sum c_k mismatch: {sum_ck}")
    first_mom = sum(k * ck for k, ck in pos_bins.items())
    expected_mom = math.comb(10, 8) * 4682270 * (1 << (45 - 28))
    _require(first_mom == expected_mom == 27617152204800, f"First moment mismatch: {first_mom}")
    # Universal n=10 4-gap boundary check
    n = 10
    expected_zeros = (
        [8]
        + list(range(n + 4, 2 * n - 3))
        + list(range(2 * n - 1, 3 * n - 6))
        + list(range(3 * n - 5, n * (n - 1) // 2))
    )
    _require(zero_bins == expected_zeros, f"4-gap zero bins mismatch: {zero_bins} != {expected_zeros}")
    _require(pos_bins[24] == 120 * 638000692, "c_24 single-K3 bin identity failed")

    # 4. Verify W17_asym_e70 (24,310 8-subsets + 24,310 9-subsets + omega=4, alpha=4 + 0 1-vertex extensions)
    w17 = data["witnesses"]["W17_asym_e70"]
    adj17 = [int(x) for x in w17["adj_bitmasks"]]
    edges17, degs17 = check_simple_and_edges(17, adj17)
    _require(edges17 == 70, f"W17 edge count mismatch: {edges17}")
    _require(degs17 == w17["sorted_degrees"], "W17 sorted degrees mismatch")
    cadj17 = complement_adj(17, adj17)
    om17 = clique_number_le_5(17, adj17)
    al17 = clique_number_le_5(17, cadj17)
    _require(om17 == 4 and al17 == 4, f"W17 (omega, alpha) mismatch: ({om17}, {al17})")
    tf8_17 = count_k3_free_m_subsets(17, adj17, 8)
    if9_17 = count_k3_free_m_subsets(17, cadj17, 9)
    _require(tf8_17 == 0 and if9_17 == 0, f"W17 LR(8,9) failure: tf8={tf8_17}, if9={if9_17}")
    ext17 = count_one_vertex_extensions(17, adj17, 8, 9)
    _require(ext17 == 0, f"Expected 0 1-vertex extensions of W17 to Asym89(18), got {ext17}")

    # 5. Verify W16_catstar_e63 (Cat*(16) + 0 1-vertex extensions to Asym89(17))
    w16 = data["witnesses"]["W16_catstar_e63"]
    adj16 = [int(x) for x in w16["adj_bitmasks"]]
    edges16, degs16 = check_simple_and_edges(16, adj16)
    _require(edges16 == 63 and degs16 == w16["sorted_degrees"], "W16_e63 edges/degrees mismatch")
    cadj16 = complement_adj(16, adj16)
    _require(clique_number_le_5(16, adj16) == 4 and clique_number_le_5(16, cadj16) == 3, "W16_e63 (omega,alpha) != (4,3)")
    _require(count_k3_free_m_subsets(16, adj16, 8) == 0, "W16_e63 failed 8->K3")
    _require(count_k3_free_m_subsets(16, cadj16, 9) == 0, "W16_e63 failed 9->I3")
    ext16 = count_one_vertex_extensions(16, adj16, 8, 9)
    _require(ext16 == 0, f"Expected 0 1-vertex extensions of W16_e63 to Asym89(17), got {ext16}")

    # 6. Verify all 8 canonical Sub3_7(12) Graph6 witnesses and 0 extensions to Sub3_7(13)
    sub12_list = data["witnesses"]["Sub3_7_12_all_8_canonical"]
    _require(len(sub12_list) == 8, f"Expected 8 Sub3_7(12) graphs, got {len(sub12_list)}")
    seen_g6: set[str] = set()
    for item in sub12_list:
        g6 = item["g6"]
        _require(g6 not in seen_g6, f"Duplicate g6 {g6}")
        seen_g6.add(g6)
        n12, adj12 = parse_graph6(g6)
        _require(n12 == 12 and adj12 == item["adj"], f"Graph6 decode mismatch for {g6}")
        e12, _ = check_simple_and_edges(12, adj12)
        _require(e12 == item["edges"], f"Edge count mismatch for {g6}")
        cadj12 = complement_adj(12, adj12)
        _require(clique_number_le_5(12, adj12) == 3 and clique_number_le_5(12, cadj12) == 3, f"(omega,alpha) != (3,3) for {g6}")
        _require(count_k3_free_m_subsets(12, adj12, 7) == 0, f"{g6} failed 7->K3")
        _require(count_k3_free_m_subsets(12, cadj12, 9) == 0, f"{g6} failed 9->I3")
        ext12 = count_one_vertex_extensions(12, adj12, 7, 9, forbid_k=4, forbid_i=4)
        _require(ext12 == 0, f"Sub3_7(12) witness {g6} unexpectedly extended to m=13 ({ext12})")

    # 7. Independent clean-room enumeration for d = 1..6
    small = burnside_small_orders_exact(6)
    _require(small["A000088"] == seqs["A000088_1_10"][:6], "Small A000088 mismatch")
    _require(small["Cat55"] == seqs["Cat55_1_10"][:6], "Small Cat55 mismatch")
    _require(small["CatStar"] == seqs["CatStar_1_10"][:6], "Small CatStar mismatch")
    _require(small["MCat"] == seqs["MCat_K6I4free_LR79_1_10"][:6], "Small MCat mismatch")
    _require(small["MCatStar"] == seqs["MCatStar_K5I4free_LR79_1_10"][:6], "Small MCatStar mismatch")
    _require(small["Sub3_7"] == seqs["Sub3_7_complete_1_13"][:6], "Small Sub3_7 mismatch")

    # 8. Hygiene audit (0 ASCII-36, 0 sorry/decide/omega in Lean, 0 ast.Assert in Python verifier)
    for p in (json_path, lean_path, Path(__file__).resolve()):
        txt = p.read_text(encoding="utf-8")
        _require(chr(36) not in txt, f"Forbidden ASCII-36 character in {p.name}")
    import re
    lean_txt = lean_path.read_text(encoding="utf-8")
    no_block = re.sub(r"/-.*?-/", "", lean_txt, flags=re.S)
    code_only = chr(10).join(ln.split("--")[0] for ln in no_block.splitlines())
    for banned in ("sorry", "native_decide", "decide", "omega", "axiom "):
        _require(banned.strip() not in re.findall(r"[A-Za-z0-9_]+", code_only),
                 f"Banned token {banned!r} found in active Lean code")
    tree = ast.parse(Path(__file__).resolve().read_text(encoding="utf-8"))
    asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    _require(len(asserts) == 0, f"Found {len(asserts)} ast.Assert nodes in verifier")

    return {
        "ok": True,
        "w17_edges": edges17,
        "w17_checked_subsets": math.comb(17, 8) + math.comb(17, 9),
        "w17_extensions_to_18": ext17,
        "w16_e63_extensions_to_17": ext16,
        "sub3_7_12_verified_count": len(sub12_list),
        "tf8_10_first_moment": first_mom,
        "asym89_10": seqs["Asym89_nonvacuous_1_10"][9],
        "cat55_10": seqs["Cat55_1_10"][9],
    }


if __name__ == "__main__":
    summary = verify_package()
    print(json.dumps(summary, indent=2, sort_keys=True))
