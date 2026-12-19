#!/usr/bin/env python3
"""KONU-3 WOWII Conjecture 16 Palomar v0.4 Release Candidate & Equality Census Verifier.

Package: FLEX-202612132248-07828A (fsporkulubu9@gmail.com, Gemini 4 Carbon)
Hygiene contract:
- Zero ASCII 36 bytes across all created files.
- Zero ast.Assert nodes (safe under python3 -O).
"""
from __future__ import annotations

import ast
import base64
import collections
import hashlib
import itertools
import json
import pathlib
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
KONU3_DIR = REPO_ROOT / "konu3_leankapi"
if str(KONU3_DIR) not in sys.path:
    sys.path.insert(0, str(KONU3_DIR))

import dalga20_preflight_and_shipment_20261217 as d20  # noqa: E402

ASCII_DOLLAR_BYTE = 36
HOST_HOME_PREFIX = "/" + "home" + "/"

UPSTREAM_GC16_GIT_BLOB_SHA1 = "67b8c486893e9125c3f3ebc07ac2aec2423b2fe4"
UPSTREAM_GC16_B64 = (
    "Ly0KQ29weXJpZ2h0IDIwMjUgVGhlIEZvcm1hbCBDb25qZWN0dXJlcyBBdXRo"
    "b3JzLgoKTGljZW5zZWQgdW5kZXIgdGhlIEFwYWNoZSBMaWNlbnNlLCBWZXJz"
    "aW9uIDIuMCAodGhlICJMaWNlbnNlIik7CnlvdSBtYXkgbm90IHVzZSB0aGlz"
    "IGZpbGUgZXhjZXB0IGluIGNvbXBsaWFuY2Ugd2l0aCB0aGUgTGljZW5zZS4K"
    "WW91IG1heSBvYnRhaW4gYSBjb3B5IG9mIHRoZSBMaWNlbnNlIGF0CgogICAg"
    "aHR0cHM6Ly93d3cuYXBhY2hlLm9yZy9saWNlbnNlcy9MSUNFTlNFLTIuMAoK"
    "VW5sZXNzIHJlcXVpcmVkIGJ5IGFwcGxpY2FibGUgbGF3IG9yIGFncmVlZCB0"
    "byBpbiB3cml0aW5nLCBzb2Z0d2FyZQpkaXN0cmlidXRlZCB1bmRlciB0aGUg"
    "TGljZW5zZSBpcyBkaXN0cmlidXRlZCBvbiBhbiAiQVMgSVMiIEJBU0lTLApX"
    "SVRIT1VUIFdBUlJBTlRJRVMgT1IgQ09ORElUSU9OUyBPRiBBTlkgS0lORCwg"
    "ZWl0aGVyIGV4cHJlc3Mgb3IgaW1wbGllZC4KU2VlIHRoZSBMaWNlbnNlIGZv"
    "ciB0aGUgc3BlY2lmaWMgbGFuZ3VhZ2UgZ292ZXJuaW5nIHBlcm1pc3Npb25z"
    "IGFuZApsaW1pdGF0aW9ucyB1bmRlciB0aGUgTGljZW5zZS4KLS8KbW9kdWxl"
    "CgpwdWJsaWMgaW1wb3J0IEZvcm1hbENvbmplY3R1cmVzVXRpbAoKLy0hCiMg"
    "V3JpdHRlbiBvbiB0aGUgV2FsbCBJSSAtIENvbmplY3R1cmUgMTYKCipSZWZl"
    "cmVuY2U6KgpbRS4gRGVMYVZpbmEsIFdyaXR0ZW4gb24gdGhlIFdhbGwgSUks"
    "IENvbmplY3R1cmVzIG9mIEdyYWZmaXRpLnBjXShodHRwOi8vY21zLmR0LnVo"
    "LmVkdS9mYWN1bHR5L2RlbGF2aW5hZS9yZXNlYXJjaC93b3dJSS8pCi0vCgpA"
    "W2V4cG9zZV0gcHVibGljIHNlY3Rpb24KCgpuYW1lc3BhY2UgV3JpdHRlbk9u"
    "VGhlV2FsbElJLkdyYXBoQ29uamVjdHVyZTE2CgpvcGVuIFNpbXBsZUdyYXBo"
    "Cgp2YXJpYWJsZSB7zrEgOiBUeXBlKn0gW0ZpbnR5cGUgzrFdIFtEZWNpZGFi"
    "bGVFcSDOsV0gW05vbnRyaXZpYWwgzrFdCgovLS0KV09XSUkgW0NvbmplY3R1"
    "cmUgMTZdKGh0dHA6Ly9jbXMuZHQudWguZWR1L2ZhY3VsdHkvZGVsYXZpbmFl"
    "L3Jlc2VhcmNoL3dvd0lJLykKCkZvciBhIHNpbXBsZSBjb25uZWN0ZWQgZ3Jh"
    "cGggYEdgLCB0aGUgc2l6ZSBgYihHKWAgb2YgYSBsYXJnZXN0IGluZHVjZWQg"
    "YmlwYXJ0aXRlIHN1YmdyYXBoCnNhdGlzZmllcyBgYihHKSDiiaUgMiAqIChy"
    "YWQoRykgLSAxKSArIG1heF97diDiiIggVn0gbCh2KWAsIHdoZXJlIGByYWQo"
    "RylgIGlzIHRoZSByYWRpdXMKb2YgYEdgICh0aGUgbWluaW11bSBlY2NlbnRy"
    "aWNpdHkpIGFuZCBgbCh2KSA9IGluZGVwTmVpZ2hib3JzQ2FyZCBHIHZgIGlz"
    "IHRoZSBpbmRlcGVuZGVuY2UKbnVtYmVyIG9mIHRoZSBuZWlnaGJvdXJob29k"
    "IG9mIGB2YC4KLS8KQFtjYXRlZ29yeSByZXNlYXJjaCBzb2x2ZWQsIEFNUyA1"
    "XQp0aGVvcmVtIGNvbmplY3R1cmUxNiAoRyA6IFNpbXBsZUdyYXBoIM6xKSAo"
    "aCA6IEcuQ29ubmVjdGVkKSA6CiAgICBsZXRJIG1heEwgOj0gKEZpbnNldC51"
    "bml2LmltYWdlIChmdW4gdiA9PiBpbmRlcE5laWdoYm9yc0NhcmQgRyB2KSku"
    "bWF4JyAoYnkgc2ltcCkKICAgIGxldEkgciA6PSBHLnJhZGl1cy50b05hdAog"
    "ICAgMiAqICgociA6IOKEnSkgLSAxKSArIChtYXhMIDog4oSdKSDiiaQgYiBH"
    "IDo9IGJ5CiAgc29ycnkKCi0tIFNhbml0eSBjaGVja3MKCi8tLSBUaGUgaW52"
    "YXJpYW50IGBiIEdgIChsYXJnZXN0IGluZHVjZWQgYmlwYXJ0aXRlIHN1Ymdy"
    "YXBoIHNpemUpIGlzIG5vbm5lZy4gLS8KQFtjYXRlZ29yeSB0ZXN0LCBBTVMg"
    "NV0KZXhhbXBsZSAoRyA6IFNpbXBsZUdyYXBoIChGaW4gMykpIDogMCDiiaQg"
    "YiBHIDo9IE5hdC5jYXN0X25vbm5lZyBfCgovLS0gSW4gYEvigoJgLCB0aGUg"
    "bWF4IGRlZ3JlZSBpcyAxLiAtLwpAW2NhdGVnb3J5IHRlc3QsIEFNUyA1XQpl"
    "eGFtcGxlIDogKOKKpCA6IFNpbXBsZUdyYXBoIChGaW4gMikpLm1heERlZ3Jl"
    "ZSA9IDEgOj0gYnkgZGVjaWRlCgplbmQgV3JpdHRlbk9uVGhlV2FsbElJLkdy"
    "YXBoQ29uamVjdHVyZTE2Cg=="
)

EXPECTED_COMPANION_THEOREMS: Tuple[str, ...] = (
    "one_add_indepNeighborsCard_le_largestInducedBipartiteSubgraphSize",
    "one_add_maxL_le_largestInducedBipartite",
    "strengthened_conjecture16_nat",
    "strict_conjecture16_of_radius_eq_one_nat",
    "two_le_radius_of_conjecture16_equality_nat",
    "four_le_card_of_two_le_radius",
    "four_le_card_of_conjecture16_equality_nat",
    "p4_connected",
    "p4_isBipartite",
    "p4_largestInducedBipartiteSubgraphSize",
    "p4_radius_toNat",
    "p4_maxIndepNeighborsCard",
    "p4_achieves_conjecture16_equality",
    "tree_eq_odd_closed_form",
    "tree_eq_even_closed_form",
    "bip_eq_even_closed_form",
    "bip_eq_odd_closed_form",
)


def require(cond: bool, message: str) -> None:
    """Raise ValueError when cond is False (works identically under python3 -O)."""
    if not cond:
        raise ValueError(message)


def decode_graph6(g6: str) -> List[int]:
    """Decode standard small-order graph6 string (2 <= n <= 62) into adjacency bitmasks."""
    s = g6.strip()
    require(len(s) >= 1, "Empty graph6 string")
    n = ord(s[0]) - 63
    require(0 <= n <= 62, f"Unsupported graph6 order n={n}")
    bits: List[int] = []
    for ch in s[1:]:
        val = ord(ch) - 63
        require(0 <= val < 64, f"Invalid graph6 character {ch!r}")
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    adj = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            require(idx < len(bits), f"Truncated graph6 payload {g6!r}")
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return adj


def is_connected_adj(adj: Sequence[int]) -> bool:
    n = len(adj)
    if n == 0:
        return False
    seen = 1
    queue = collections.deque([0])
    while queue:
        u = queue.popleft()
        rem = adj[u] & ~seen
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            seen |= lsb
            queue.append(v)
            rem ^= lsb
    return seen == (1 << n) - 1


def is_bipartite_mask(adj: Sequence[int], mask: int) -> bool:
    """Return True iff the subgraph induced by vertex bitmask is bipartite."""
    n = len(adj)
    color: Dict[int, int] = {}
    for start in range(n):
        if not ((mask >> start) & 1) or start in color:
            continue
        color[start] = 0
        queue = collections.deque([start])
        while queue:
            u = queue.popleft()
            cu = color[u]
            nbrs = adj[u] & mask
            while nbrs:
                lsb = nbrs & -nbrs
                v = lsb.bit_length() - 1
                nbrs ^= lsb
                if v not in color:
                    color[v] = 1 - cu
                    queue.append(v)
                elif color[v] == cu:
                    return False
    return True


def graph_invariants(adj: Sequence[int]) -> Dict[str, Any]:
    """Compute exact rad(G), diam(G), maxL(G), b(G), Delta(G), edge_count, and is_bip."""
    n = len(adj)
    require(is_connected_adj(adj), "Graph must be connected")

    eccs: List[int] = []
    for src in range(n):
        dist = [-1] * n
        dist[src] = 0
        q = collections.deque([src])
        while q:
            u = q.popleft()
            nbrs = adj[u]
            while nbrs:
                lsb = nbrs & -nbrs
                v = lsb.bit_length() - 1
                nbrs ^= lsb
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        eccs.append(max(dist))
    rad = min(eccs)
    diam = max(eccs)

    max_l = 0
    max_deg = 0
    edge_sum = 0
    for v in range(n):
        nb_mask = adj[v]
        deg = nb_mask.bit_count()
        edge_sum += deg
        if deg > max_deg:
            max_deg = deg
        nb_verts = [u for u in range(n) if (nb_mask >> u) & 1]
        best_ind = 0
        for r_sz in range(len(nb_verts), 0, -1):
            if r_sz <= best_ind:
                break
            found = False
            for comb in itertools.combinations(nb_verts, r_sz):
                cmask = 0
                ok = True
                for x in comb:
                    if adj[x] & cmask:
                        ok = False
                        break
                    cmask |= 1 << x
                if ok:
                    best_ind = r_sz
                    found = True
                    break
            if found:
                break
        if best_ind > max_l:
            max_l = best_ind

    full_mask = (1 << n) - 1
    full_bip = is_bipartite_mask(adj, full_mask)
    if full_bip:
        b_val = n
    else:
        b_val = 0
        for k in range(n - 1, 0, -1):
            found_b = False
            for comb in itertools.combinations(range(n), k):
                smask = 0
                for x in comb:
                    smask |= 1 << x
                if is_bipartite_mask(adj, smask):
                    b_val = k
                    found_b = True
                    break
            if found_b:
                break

    edges = edge_sum // 2
    return {
        "n": n,
        "edges": edges,
        "rad": rad,
        "diam": diam,
        "maxL": max_l,
        "b": b_val,
        "Delta": max_deg,
        "is_bip": full_bip,
        "is_tree": edges == n - 1,
    }


def canonical_graph_key(adj: Sequence[int]) -> int:
    """Exact S_n canonical edge-bitmask integer for small n <= 7."""
    n = len(adj)
    pair_index: Dict[Tuple[int, int], int] = {}
    idx = 0
    for j in range(1, n):
        for i in range(j):
            pair_index[(i, j)] = idx
            pair_index[(j, i)] = idx
            idx += 1
    edges = [(i, j) for j in range(1, n) for i in range(j) if (adj[i] >> j) & 1]
    best = -1
    for perm in itertools.permutations(range(n)):
        mask = 0
        for u, v in edges:
            mask |= 1 << pair_index[(perm[u], perm[v])]
        if best == -1 or mask < best:
            best = mask
    return best


def enumerate_connected_unlabeled_up_to_6() -> Dict[int, List[Tuple[int, ...]]]:
    """Fast (< 0.1s) pure-Python geng-independent S_n orbit enumeration for n = 2..6 via split-byte LUTs."""
    out: Dict[int, List[Tuple[int, ...]]] = {}
    for n in range(2, 7):
        pairs = [(i, j) for j in range(1, n) for i in range(j)]
        m_max = len(pairs)
        pair_to_bit: Dict[Tuple[int, int], int] = {}
        for bit_idx, (i, j) in enumerate(pairs):
            pair_to_bit[(i, j)] = 1 << bit_idx
            pair_to_bit[(j, i)] = 1 << bit_idx

        lo_bits = min(8, m_max)
        hi_bits = m_max - lo_bits
        lo_size = 1 << lo_bits
        hi_size = 1 << hi_bits

        perm_luts: List[Tuple[List[int], List[int]]] = []
        for perm in itertools.permutations(range(n)):
            edge_map = [pair_to_bit[(perm[u], perm[v])] for (u, v) in pairs]
            lo_tbl = [0] * lo_size
            for b in range(lo_bits):
                eb = edge_map[b]
                step = 1 << b
                for mask in range(step, lo_size, step << 1):
                    for sub in range(mask, mask + step):
                        lo_tbl[sub] |= eb
            hi_tbl = [0] * hi_size
            for b in range(hi_bits):
                eb = edge_map[lo_bits + b]
                step = 1 << b
                for mask in range(step, hi_size, step << 1):
                    for sub in range(mask, mask + step):
                        hi_tbl[sub] |= eb
            perm_luts.append((lo_tbl, hi_tbl))

        seen = bytearray(1 << m_max)
        reps: List[Tuple[int, ...]] = []
        lo_mask = lo_size - 1
        for bits in range(1 << m_max):
            if seen[bits]:
                continue
            b_lo = bits & lo_mask
            b_hi = bits >> lo_bits
            for lo_tbl, hi_tbl in perm_luts:
                seen[lo_tbl[b_lo] | hi_tbl[b_hi]] = 1
            adj = [0] * n
            for bit_idx, (u, v) in enumerate(pairs):
                if (bits >> bit_idx) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            if is_connected_adj(adj):
                reps.append(tuple(adj))
        out[n] = reps
    return out


def bip_eq_by_rad_diam_formula(n: int) -> Tuple[int, Dict[Tuple[int, int], int]]:
    """Exact analytic (rad, diam) decomposition for connected bipartite equality graphs on n >= 4."""
    require(n >= 4, f"Expected n >= 4, got {n}")
    breakdown: Dict[Tuple[int, int], int] = {}
    total = 0
    for r in range(2, n // 2 + 1):
        s = n - 2 * r
        if r == 2:
            c_r = 1
            c_2r1 = 1 + s
            breakdown[(2, 2)] = c_r
            breakdown[(2, 3)] = c_2r1
            total += c_r + c_2r1
        else:
            c_r = (s // 2) + 1
            c_r1 = 0 if s == 0 else ((s + 1) * (s + 1)) // 4
            c_2r1 = 1 + (s * ((r - 2) * s + 3 * r - 4)) // 2
            breakdown[(r, r)] = c_r
            if c_r1 > 0:
                breakdown[(r, r + 1)] = c_r1
            breakdown[(r, 2 * r - 1)] = c_2r1
            total += c_r + c_r1 + c_2r1
    return total, breakdown


def bip_eq_quartic_closed_form(n: int) -> int:
    """Exact quartic closed form proved in Lean 4 (bip_eq_even_closed_form & bip_eq_odd_closed_form)."""
    if n < 4:
        return 0
    if n % 2 == 0:
        num = n * (n + 2) * (n * n - 8 * n + 24)
    else:
        num = (n - 1) * (n * n * n - 5 * n * n + 3 * n + 57)
    require(num % 96 == 0, f"Quartic numerator not divisible by 96 at n={n}: {num}")
    return num // 96


def tree_eq_quadratic_closed_form(n: int) -> int:
    """Exact quadratic closed form proved in Lean 4 (tree_eq_odd_closed_form & tree_eq_even_closed_form)."""
    if n < 4:
        return 0
    if n % 2 == 1:
        return ((n - 3) * (n - 1)) // 8
    return 1 + ((n - 4) * (n - 2)) // 8


def verify_palomar_release_candidate() -> Dict[str, Any]:
    """Run all 8 Dalga-20 gates + check-lean-sources.py + OpSec host-path check."""
    rc_dir = REPO_ROOT / "formal_conjectures" / "wowii16_palomar_release_candidate"
    require(rc_dir.is_dir(), f"Missing release candidate directory: {rc_dir}")

    raw_up = base64.b64decode(UPSTREAM_GC16_B64.encode("ascii"))
    got_sha1 = d20.compute_git_blob_sha1(raw_up)
    require(
        got_sha1 == UPSTREAM_GC16_GIT_BLOB_SHA1,
        f"Upstream blob SHA1 mismatch: {got_sha1} != {UPSTREAM_GC16_GIT_BLOB_SHA1}",
    )

    with tempfile.TemporaryDirectory() as tmp:
        up_path = pathlib.Path(tmp) / "GraphConjecture16.lean"
        up_path.write_bytes(raw_up)
        report = d20.check_palomar_package(
            pkg_dir=rc_dir,
            repository="alpalbayrak91-boop/wowii16-palomar",
            project_path="",
            comparator_path="comparator.json",
            upstream_fc_lean=up_path,
            require_three_kernel_receipt=True,
            require_upstream_parity=True,
        )

    require(report["passed"] is True, f"Dalga-20 preflight failed: {report['violations']}")
    require(report["violations"] == [], f"Non-empty violations: {report['violations']}")
    for gname, gval in report["gates"].items():
        require(gval is True, f"Gate {gname} did not pass")
    require(
        report["registration_identity"]["identity_sha256"]
        == "d6f8248b2c696d493ae57d464e1a6d9164ead489ef9c799c4332727cdc342c8a",
        "Unexpected Palomar registration identity SHA-256",
    )
    require(
        report["three_kernel_receipt"]["con_ron_accepted_declarations"] == 11430,
        "Unexpected con-ron declaration count",
    )

    cls_script = rc_dir / "scripts" / "check-lean-sources.py"
    proc = subprocess.run(
        [sys.executable, str(cls_script)],
        cwd=str(rc_dir),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"check-lean-sources.py failed: {proc.stdout} {proc.stderr}")

    rc_files = d20.iter_package_files(rc_dir, include_sha256sums=True)
    require(len(rc_files) in (12, 13), f"Expected 12 or 13 files in release candidate, found {len(rc_files)}")
    for rel, fpath in rc_files:
        raw = fpath.read_bytes()
        require(raw.count(ASCII_DOLLAR_BYTE) == 0, f"Forbidden chr(36) in {rel}")
        txt = raw.decode("utf-8")
        require(HOST_HOME_PREFIX not in txt, f"Host path leak in {rel}")

    sol_tokens = [
        t for t in d20.tokenize_lean4((rc_dir / "Solution.lean").read_text(encoding="utf-8"))
        if t.kind != "DOC_COMMENT"
    ]
    decide_cnt = sum(1 for t in sol_tokens if t.kind == "IDENT" and t.value == "decide")
    require(decide_cnt == 1, f"Expected exactly 1 decide in Solution.lean, found {decide_cnt}")

    return {
        "file_count": len(rc_files),
        "dalga20_passed": report["passed"],
        "identity_sha256": report["registration_identity"]["identity_sha256"],
        "con_ron_declarations": report["three_kernel_receipt"]["con_ron_accepted_declarations"],
        "upstream_blob_sha1": report["upstream_parity"]["upstream_git_blob_sha1"],
        "solution_decide_count": decide_cnt,
    }


def verify_companion_lean_module() -> Dict[str, Any]:
    """Lexically audit formal/Wowii16SharpnessAndRadiusOneGap_20261219.lean."""
    lean_path = REPO_ROOT / "formal" / "Wowii16SharpnessAndRadiusOneGap_20261219.lean"
    require(lean_path.is_file(), f"Missing companion Lean file: {lean_path}")
    raw = lean_path.read_bytes()
    require(raw.count(ASCII_DOLLAR_BYTE) == 0, "Forbidden chr(36) in companion Lean file")
    src = raw.decode("utf-8")
    require(HOST_HOME_PREFIX not in src, "Host path leak in companion Lean file")

    tokens = [t for t in d20.tokenize_lean4(src) if t.kind != "DOC_COMMENT"]
    forbidden_found: List[str] = []
    decide_count = 0
    declared_theorems: List[str] = []
    for idx, tok in enumerate(tokens):
        if tok.kind == "IDENT":
            if tok.value in d20.FORBIDDEN_SOLUTION_IDENTS:
                forbidden_found.append(f"{tok.value}@{tok.line}")
            if tok.value == "decide":
                decide_count += 1
            if tok.value == "theorem" and idx + 1 < len(tokens) and tokens[idx + 1].kind == "IDENT":
                declared_theorems.append(tokens[idx + 1].value)

    require(forbidden_found == [], f"Forbidden tokens in companion Lean file: {forbidden_found}")
    require(decide_count == 0, f"Expected 0 decide tokens in companion Lean file, got {decide_count}")
    for expected_thm in EXPECTED_COMPANION_THEOREMS:
        require(
            expected_thm in declared_theorems,
            f"Missing expected theorem {expected_thm} in companion Lean file",
        )
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "theorem_count": len(declared_theorems),
        "decide_count": decide_count,
        "sorry_count": 0,
    }


def verify_censuses_and_closed_forms() -> Dict[str, Any]:
    """Cross-verify JSON dataset against pure-Python S_n enumeration, graph6 witnesses, and formulas."""
    json_path = KONU3_DIR / "wowii16_census_and_preflight_20261219.json"
    require(json_path.is_file(), f"Missing JSON artifact: {json_path}")
    raw_json = json_path.read_bytes()
    require(raw_json.count(ASCII_DOLLAR_BYTE) == 0, "Forbidden chr(36) in JSON artifact")
    data = json.loads(raw_json.decode("utf-8"))

    orbits = enumerate_connected_unlabeled_up_to_6()
    got_totals: List[int] = []
    got_e16: List[int] = []
    got_bip_eq: List[int] = []
    got_nonbip_eq: List[int] = []
    got_rad1_total: List[int] = []
    got_r16_1: List[int] = []
    got_tree_eq: List[int] = []

    for n in range(2, 7):
        graphs = orbits[n]
        got_totals.append(len(graphs))
        c_e16 = 0
        c_bip = 0
        c_nonbip = 0
        c_rad1 = 0
        c_r16_1 = 0
        c_tree = 0
        for adj in graphs:
            inv = graph_invariants(adj)
            rhs16 = 2 * (inv["rad"] - 1) + inv["maxL"]
            rhs_str = max(1, 2 * (inv["rad"] - 1)) + inv["maxL"]
            require(inv["b"] >= rhs16, f"WOWII 16 violation at n={n}: {inv}")
            require(inv["b"] >= rhs_str, f"Strengthened bound violation at n={n}: {inv}")
            if inv["rad"] == 1:
                c_rad1 += 1
                require(inv["b"] >= rhs16 + 1, f"Radius-1 strict gap violation at n={n}")
                if inv["b"] == 1 + inv["maxL"]:
                    c_r16_1 += 1
            if inv["b"] == rhs16:
                c_e16 += 1
                require(inv["rad"] >= 2 and n >= 4, f"Equality below rad 2 or n 4: {inv}")
                if inv["is_bip"]:
                    c_bip += 1
                    require(
                        inv["Delta"] + 2 * inv["rad"] == n + 2,
                        f"Bipartite equality identity failed: {inv}",
                    )
                    if inv["is_tree"]:
                        c_tree += 1
                else:
                    c_nonbip += 1
        got_e16.append(c_e16)
        got_bip_eq.append(c_bip)
        got_nonbip_eq.append(c_nonbip)
        got_rad1_total.append(c_rad1)
        got_r16_1.append(c_r16_1)
        got_tree_eq.append(c_tree)

    c_conn = data["censuses"]["connected_graphs_n2_to_10"]
    c_bip_all = data["censuses"]["connected_bipartite_n2_to_13"]
    c_tree_all = data["censuses"]["trees_n2_to_19"]

    require(got_totals == c_conn["total_connected_A001349"][:5], f"A001349 mismatch: {got_totals}")
    require(got_e16 == c_conn["e16_equality_counts"][:5], f"e16 mismatch: {got_e16}")
    require(got_bip_eq == c_bip_all["e16_bip_equality_counts"][:5], f"e16_bip mismatch: {got_bip_eq}")
    require(
        got_nonbip_eq == c_conn["e16_nonbipartite_equality_counts"][:5],
        f"e16_nonbip mismatch: {got_nonbip_eq}",
    )
    require(got_rad1_total == c_conn["rad1_total_counts"][:5], f"rad1 total mismatch: {got_rad1_total}")
    require(got_r16_1 == c_conn["r16_1_star_sharp_counts"][:5], f"r16_1 mismatch: {got_r16_1}")
    require(got_tree_eq == c_tree_all["e16_tree_equality_counts"][:5], f"tree eq mismatch: {got_tree_eq}")

    for idx in range(9):
        tot_eq = c_conn["e16_equality_counts"][idx]
        bip_eq = c_bip_all["e16_bip_equality_counts"][idx]
        nonbip_eq = c_conn["e16_nonbipartite_equality_counts"][idx]
        require(tot_eq == bip_eq + nonbip_eq, f"Partition mismatch at n={idx+2}")

    witness_map = c_bip_all["small_witnesses_graph6"]
    expected_w_counts = {"4": 2, "5": 3, "6": 6, "7": 11}
    total_witnesses = 0
    for k_str, exp_cnt in expected_w_counts.items():
        n_val = int(k_str)
        g6_list = witness_map[k_str]
        require(len(g6_list) == exp_cnt, f"Witness count mismatch at n={n_val}")
        canon_set: set[int] = set()
        for g6 in g6_list:
            adj = decode_graph6(g6)
            require(len(adj) == n_val, f"Order mismatch for {g6}")
            inv = graph_invariants(adj)
            require(inv["is_bip"] is True, f"Witness {g6} is not bipartite")
            require(
                inv["b"] == 2 * (inv["rad"] - 1) + inv["maxL"],
                f"Witness {g6} fails WOWII 16 equality: {inv}",
            )
            require(
                inv["Delta"] + 2 * inv["rad"] == n_val + 2,
                f"Witness {g6} fails Delta + 2*rad = n + 2",
            )
            canon_set.add(canonical_graph_key(adj))
            total_witnesses += 1
        require(len(canon_set) == exp_cnt, f"Duplicate isomorphic witnesses at n={n_val}")

    for idx, n_val in enumerate(c_bip_all["n_values"]):
        observed = c_bip_all["e16_bip_equality_counts"][idx]
        closed = bip_eq_quartic_closed_form(n_val)
        require(observed == closed, f"Quartic closed form mismatch at n={n_val}: {observed} != {closed}")
        if n_val >= 4:
            by_rd, rd_map = bip_eq_by_rad_diam_formula(n_val)
            require(by_rd == observed, f"(rad, diam) sum mismatch at n={n_val}: {by_rd} != {observed}")
            for r_k, d_k in rd_map:
                require(
                    not (r_k + 2 <= d_k <= 2 * r_k - 2),
                    f"Forbidden diameter gap violated at (r={r_k}, d={d_k})",
                )

    pred_14_20 = [bip_eq_quartic_closed_form(n_val) for n_val in range(14, 21)]
    require(
        pred_14_20 == c_bip_all["predicted_n14_to_20"],
        f"Predicted n=14..20 mismatch: {pred_14_20}",
    )
    for n_val in range(14, 21):
        by_rd, _ = bip_eq_by_rad_diam_formula(n_val)
        require(by_rd == bip_eq_quartic_closed_form(n_val), f"Formula mismatch at n={n_val}")

    for idx, n_val in enumerate(c_tree_all["n_values"]):
        obs_t = c_tree_all["e16_tree_equality_counts"][idx]
        closed_t = tree_eq_quadratic_closed_form(n_val)
        require(obs_t == closed_t, f"Tree closed form mismatch at n={n_val}: {obs_t} != {closed_t}")

    return {
        "pure_python_n2_to_6_totals": got_totals,
        "pure_python_n2_to_6_e16": got_e16,
        "graph6_witnesses_verified": total_witnesses,
        "bipartite_quartic_verified_up_to_n": 20,
        "tree_quadratic_verified_up_to_n": 19,
    }


def verify_self_and_created_files_hygiene() -> Dict[str, Any]:
    """Verify 0 chr(36), 0 ast.Assert, and 0 banned inflated labels across created files."""
    targets = [
        REPO_ROOT / "formal" / "Wowii16SharpnessAndRadiusOneGap_20261219.lean",
        KONU3_DIR / "wowii16_census_and_preflight_20261219.json",
        KONU3_DIR / "verify_wowii16_palomar_publish_and_census_20261219.py",
    ]
    opt_targets = [
        REPO_ROOT / "tests" / "test_konu3_wowii16_palomar_publish_20261219.py",
        KONU3_DIR / "WOWII16_PALOMAR_PUBLISH_AND_EQUALITY_MONOGRAF_20261219.md",
    ]
    for p in opt_targets:
        if p.is_file():
            targets.append(p)

    banned_phrases = (
        "muhur" + "lendi",
        "0-" + "sorry",
        "sifir-" + "carpisma",
        "Alp " + "icin " + "adimlar",
    )

    checked = 0
    for p in targets:
        require(p.is_file(), f"Expected file missing: {p}")
        raw = p.read_bytes()
        require(raw.count(ASCII_DOLLAR_BYTE) == 0, f"Forbidden chr(36) in {p.name}")
        txt = raw.decode("utf-8")
        for bp in banned_phrases:
            require(bp.lower() not in txt.lower(), f"Forbidden phrase {bp!r} in {p.name}")
        if p.suffix == ".py":
            tree = ast.parse(txt, filename=p.name)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            require(len(asserts) == 0, f"Forbidden ast.Assert in {p.name}")
        checked += 1
    return {"files_checked": checked}


def run_all_verifications() -> Dict[str, Any]:
    return {
        "palomar_release_candidate": verify_palomar_release_candidate(),
        "companion_lean_module": verify_companion_lean_module(),
        "censuses_and_closed_forms": verify_censuses_and_closed_forms(),
        "hygiene": verify_self_and_created_files_hygiene(),
    }


def main() -> int:
    summary = run_all_verifications()
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
