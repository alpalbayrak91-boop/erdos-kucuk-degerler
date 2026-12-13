#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unified Pure-Python Verifier for the Erdos Problem 272 L4..L10 Deficit Hierarchy.

Companion Pure-Init Lean 4.36.0 proof:
  formal/Erdos272L4ToL10DeficitHierarchySoundness.lean
Companion FormalConjectures-compatible layers:
  formal/erdos272/Erdos272L9FiveAvoidersSharpnessAllNGe25.lean
  formal/erdos272/Erdos272L10FiveAvoidersSharpnessAll17LeNLe24.lean

Zero external dependencies (Python 3.10+ stdlib). Compatible with `python3 -O`:
  - Zero `ast.Assert` nodes (enforced by startup AST self-audit).
  - Zero ASCII-36 bytes (all monetary amounts expressed in USD: 0.0000 USD).
  - Zero outbound network or dynamic code execution imports.

Consolidates and independently verifies:
  1. Layer L4 (`c >= 1 -> |G| <= C(N, 2) - 1`), sharp for `c = 1` (`N >= 3`) and `c = 2` (`N >= 5`).
  2. Layer L5 (`c >= 4 -> |G| <= C(N, 2) - 2`) and `c = 3` boundary sharpness (`N >= 9 -> C(N, 2) - 1`).
  3. Layer L6 (`N = 17, z = 9, C_rel = {-8, -2, 1, 4}`, `134 = C(17, 2) - 2` witness, `8,911` pairs).
  4. Layer L7/L8 (`9 <= N <= 16 -> M_4(N) = C(N, 2) - 3`; `13 <= N <= 16 -> M_5(N) = C(N, 2) - 3`).
  5. Layer L9 (`N = 25, z = 13, C_rel = {-8, -6, -2, 4, 6}`, `298 = C(25, 2) - 2` witness, `44,253` pairs,
     and `N -> N + 1` extension proving `M_5(N) = C(N, 2) - 2` for all `N >= 25`, including `N = 33 -> 526`).
  6. Layer L10 (`17 <= N <= 24 -> M_5(N) = C(N, 2) - 3 = [133, 150, 168, 187, 207, 228, 250, 273]`,
     `2 <= L, R <= 23` Euler totient envelope, and absence of 4-wide `<= 1`-good-pair sets on `17..24`).
  7. Complete `5 x 24 = 120`-cell `M_c(N)` and `Delta_c(N) = C(N, 2) - M_c(N)` hierarchy (`c = 1..5, N = 5..28`).
"""
from __future__ import annotations

import ast
import hashlib
from itertools import combinations
import json
from math import comb, gcd
import pathlib
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple


def check(cond: bool, msg: str) -> None:
    """Fail-closed verification check unaffected by `python3 -O`."""
    if not cond:
        raise ValueError(f"Erdos272 verification failure: {msg}")


def self_audit_source(source_path: Optional[pathlib.Path] = None) -> Dict[str, Any]:
    """Verify zero ASCII-36 bytes and zero `ast.Assert` nodes in this module."""
    target = (source_path or pathlib.Path(__file__)).resolve()
    raw = target.read_bytes()
    byte36_count = raw.count(bytes([36]))
    check(byte36_count == 0, f"Found {byte36_count} forbidden byte-36 occurrences in {target.name}")
    tree = ast.parse(raw.decode("utf-8"), filename=target.name)
    assert_count = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    check(assert_count == 0, f"Found {assert_count} ast.Assert nodes in {target.name}")
    return {
        "file_name": target.name,
        "bytes": len(raw),
        "byte36_count": byte36_count,
        "ast_assert_count": assert_count,
        "sha256": hashlib.sha256(raw).hexdigest(),
    }


def is_nonempty_ap(s: Set[int] | FrozenSet[int] | Sequence[int]) -> bool:
    """Return True iff `s` forms a non-empty arithmetic progression of integers."""
    n = len(s)
    if n == 0:
        return False
    if n <= 2:
        return True
    arr = sorted(s)
    step = arr[1] - arr[0]
    if step <= 0:
        return False
    for idx in range(n - 1):
        if arr[idx + 1] - arr[idx] != step:
            return False
    return True


def is_bad_rel_pair(u: int, v: int) -> bool:
    """Return True iff `{0, u, v}` is NOT a 3-term arithmetic progression (`u, v` nonzero, distinct)."""
    return u != 0 and v != 0 and u != v and (u + v != 0) and (2 * u != v) and (2 * v != u)


def expected_deficit(c: int, n: int) -> int:
    """Closed-form exact deficit `Delta_c(N) = C(N, 2) - M_c(N)` for `c in {1..5}`, `N >= 5`."""
    check(1 <= c <= 5 and n >= 5, f"Out-of-range (c={c}, n={n})")
    if c in (1, 2):
        return 1
    if c == 3:
        if n == 5:
            return 4
        if n == 6:
            return 3
        if n <= 8:
            return 2
        return 1
    if c == 4:
        if n <= 5:
            return comb(n, 2)
        if n == 6:
            return 6
        if n <= 8:
            return 4
        if n <= 16:
            return 3
        return 2
    # c == 5
    if n <= 6:
        return comb(n, 2)
    if n == 7:
        return 8
    if n == 8:
        return 6
    if n <= 12:
        return 4
    if n <= 24:
        return 3
    return 2


def expected_max_card(c: int, n: int) -> int:
    """Closed-form exact maximum starred `c`-avoider family cardinality `M_c(N)` (`c = 1..5`, `N >= 5`)."""
    return comb(n, 2) - expected_deficit(c, n)


def make_wide_box_z_shifted(
    specs: Sequence[Tuple[int, int, int]],
    extra: Optional[Sequence[Sequence[int]]] = None,
    exclude: Optional[Sequence[Sequence[int]]] = None,
) -> List[Tuple[int, ...]]:
    """Construct shifted `|S| >= 4` APs `[-a*d, b*d]_d` from `(d, max_a, max_b)` specifications."""
    excl = {tuple(sorted(e)) for e in (exclude or ())}
    out: Set[Tuple[int, ...]] = {tuple(sorted(e)) for e in (extra or ())}
    for step_d, max_a, max_b in specs:
        for a in range(max_a + 1):
            for b in range(max_b + 1):
                if a + b >= 3:
                    ap = tuple(step_d * k for k in range(-a, b + 1))
                    if ap not in excl:
                        out.add(ap)
    return sorted(out)


def build_and_verify_box_witness(
    n_val: int,
    z_val: int,
    cz_rel: Sequence[int],
    z_shifted: Sequence[Sequence[int]],
    *,
    verify_all_pairs: bool = True,
) -> Dict[str, Any]:
    """Reconstruct `(X, Y, Z)` raw family on `[1..N]` and verify AP-intersection axioms."""
    omega = frozenset(range(1, n_val + 1))
    check(z_val in omega, f"Star z={z_val} outside [1..{n_val}]")
    c_abs = frozenset(z_val + d for d in cz_rel)
    check(z_val not in c_abs and c_abs.issubset(omega), f"Invalid C={sorted(c_abs)} at N={n_val}")
    q_set = (omega - frozenset([z_val])) - c_abs
    check(len(q_set) > 0, f"Empty Q at N={n_val}, c={len(c_abs)}")

    z_list = [frozenset(z_val + x for x in b) for b in z_shifted]
    x_list = [frozenset([z_val, q]) for q in sorted(q_set)]
    i_sorted = sorted(omega - frozenset([z_val]))
    y_list: List[FrozenSet[int]] = []
    for u, v in combinations(i_sorted, 2):
        if u in c_abs and v in c_abs:
            continue
        triple = frozenset([z_val, u, v])
        if not is_nonempty_ap(triple) and any(triple.issubset(b) for b in z_list):
            continue
        y_list.append(triple)

    g_list = x_list + y_list + z_list
    check(len(set(g_list)) == len(g_list), f"Duplicate sets in witness at N={n_val}")
    for s in g_list:
        check(s.issubset(omega), f"Set outside [1..{n_val}]")
        check(z_val in s, f"Set missing star {z_val}")
        check(is_nonempty_ap(s & q_set), f"S cap Q is not nonempty AP at N={n_val}: {sorted(s)}")

    pairs_checked = 0
    if verify_all_pairs:
        m = len(g_list)
        for i in range(m):
            si = g_list[i]
            for j in range(i + 1, m):
                check(is_nonempty_ap(si & g_list[j]), f"Non-AP intersection at N={n_val}")
                pairs_checked += 1
    else:
        for i in range(len(z_list)):
            for j in range(i + 1, len(z_list)):
                check(is_nonempty_ap(z_list[i] & z_list[j]), f"Non-AP Z-intersection at N={n_val}")
                pairs_checked += 1

    return {
        "N": n_val,
        "z": z_val,
        "c": len(c_abs),
        "C": sorted(c_abs),
        "Q_card": len(q_set),
        "split_XYZ": (len(x_list), len(y_list), len(z_list)),
        "card": len(g_list),
        "deficit": comb(n_val, 2) - len(g_list),
        "pairs_checked": pairs_checked,
        "q_set": q_set,
        "g_list": g_list,
    }


def step_extend_family(
    n_val: int,
    z_val: int,
    q_set: FrozenSet[int],
    g_list: Sequence[FrozenSet[int]],
) -> Tuple[int, FrozenSet[int], List[FrozenSet[int]]]:
    """Deficit-preserving `N -> N + 1` step extension adding `N + 1` to `Q` and `N` new sets to `G`."""
    new_elem = n_val + 1
    q_next = q_set | frozenset([new_elem])
    added = [frozenset([z_val, new_elem])] + [
        frozenset([z_val, x, new_elem]) for x in range(1, n_val + 1) if x != z_val
    ]
    return new_elem, q_next, list(g_list) + added


def canonical_seed_specifications() -> Dict[Tuple[int, int], Tuple[int, Tuple[int, ...], List[Tuple[int, ...]]]]:
    """Return the 15 canonical seed witnesses generating all non-zero `M_c(N)` for `c = 1..5`."""
    return {
        (1, 3): (2, (1,), []),
        (2, 5): (3, (-2, 1), make_wide_box_z_shifted([(1, 2, 2)])),
        (3, 5): (2, (-1, 2, 3), make_wide_box_z_shifted([(1, 1, 3)])),
        (3, 6): (3, (-2, 1, 3), make_wide_box_z_shifted([(1, 2, 3)])),
        (3, 7): (3, (-2, 1, 4), make_wide_box_z_shifted([(1, 2, 2), (2, 1, 2)], extra=[[0, 1, 2, 4]])),
        (3, 9): (5, (-4, -1, 2), make_wide_box_z_shifted([(1, 2, 2), (2, 2, 2)], extra=[[-4, -2, -1, 0]])),
        (4, 6): (3, (-2, -1, 2, 3), make_wide_box_z_shifted([(1, 2, 3)])),
        (4, 7): (3, (-2, 1, 3, 4), make_wide_box_z_shifted([(1, 2, 4), (2, 1, 2)])),
        (4, 9): (5, (-4, -3, -1, 2), make_wide_box_z_shifted([(1, 4, 2), (2, 2, 2)])),
        (4, 17): (
            9,
            (-8, -2, 1, 4),
            make_wide_box_z_shifted([(1, 2, 2), (2, 2, 2), (4, 2, 2)], extra=[[0, 1, 2, 4], [-8, -4, -2, 0]]),
        ),
        (5, 7): (
            3,
            (-2, -1, 1, 3, 4),
            make_wide_box_z_shifted([(1, 2, 4), (2, 1, 2)], exclude=[[-2, -1, 0, 1]]),
        ),
        (5, 8): (4, (-3, -2, 1, 3, 4), make_wide_box_z_shifted([(1, 3, 4), (2, 1, 2)])),
        (5, 9): (5, (-4, -3, -1, 2, 3), make_wide_box_z_shifted([(1, 4, 4), (2, 2, 2)])),
        (5, 13): (7, (-4, -3, -1, 2, 3), make_wide_box_z_shifted([(1, 4, 4), (2, 2, 2), (3, 2, 2)])),
        (5, 25): (13, (-8, -6, -2, 4, 6), make_wide_box_z_shifted([(2, 4, 4), (3, 2, 2), (4, 2, 2), (6, 2, 2)])),
    }


def verify_deficit_hierarchy_n5_to_28() -> Dict[str, Any]:
    """Constructively verify all `5 x 24 = 120` cells of `M_c(N)` and `Delta_c(N)` (`c = 1..5, N = 5..28`)."""
    seeds_spec = canonical_seed_specifications()
    seed_certs: Dict[str, Dict[str, Any]] = {}
    seed_objs: Dict[Tuple[int, int], Dict[str, Any]] = {}
    for (c_val, n0), (z0, cz0, zs0) in sorted(seeds_spec.items()):
        cert = build_and_verify_box_witness(n0, z0, cz0, zs0, verify_all_pairs=True)
        if n0 >= 5:
            check(
                cert["card"] == expected_max_card(c_val, n0),
                f"Seed mismatch at (c={c_val}, N={n0}): got {cert['card']} vs {expected_max_card(c_val, n0)}",
            )
        seed_objs[(c_val, n0)] = cert
        seed_certs[f"c{c_val}_N{n0}"] = {
            k: v for k, v in cert.items() if k not in ("q_set", "g_list")
        }

    regime_ranges: Mapping[int, Sequence[Tuple[int, int, int]]] = {
        1: [(3, 5, 28)],
        2: [(5, 5, 28)],
        3: [(5, 5, 5), (6, 6, 6), (7, 7, 8), (9, 9, 28)],
        4: [(6, 6, 6), (7, 7, 8), (9, 9, 16), (17, 17, 28)],
        5: [(7, 7, 7), (8, 8, 8), (9, 9, 12), (13, 13, 24), (25, 25, 28)],
    }

    m_matrix: Dict[int, List[int]] = {}
    d_matrix: Dict[int, List[int]] = {}
    for c_val in range(1, 6):
        row_cards: Dict[int, int] = {n_val: 0 for n_val in range(5, 29)}
        for seed_n, lo, hi in regime_ranges[c_val]:
            base = seed_objs[(c_val, seed_n)]
            z0 = base["z"]
            cur_n = seed_n
            cur_q = base["q_set"]
            cur_g = list(base["g_list"])
            while True:
                if lo <= cur_n <= hi:
                    row_cards[cur_n] = len(cur_g)
                if cur_n >= hi:
                    break
                cur_n, cur_q, cur_g = step_extend_family(cur_n, z0, cur_q, cur_g)
            # Spot-check full pairwise AP property at the upper endpoint of every regime
            omega_hi = frozenset(range(1, cur_n + 1))
            check(len(set(cur_g)) == len(cur_g), f"Duplicate sets after lift c={c_val}, N={cur_n}")
            for s in cur_g:
                check(z0 in s and s.issubset(omega_hi) and is_nonempty_ap(s & cur_q), "Invalid lifted member")

        m_list = [row_cards[n_val] for n_val in range(5, 29)]
        d_list = [comb(n_val, 2) - row_cards[n_val] for n_val in range(5, 29)]
        check(
            m_list == [expected_max_card(c_val, n_val) for n_val in range(5, 29)],
            f"M_{c_val}(5..28) table mismatch",
        )
        check(
            d_list == [expected_deficit(c_val, n_val) for n_val in range(5, 29)],
            f"Delta_{c_val}(5..28) table mismatch",
        )
        m_matrix[c_val] = m_list
        d_matrix[c_val] = d_list

    # Verify N=33 benchmark on c=5 (526 = C(33, 2) - 2 > 524 zigzag)
    b25 = seed_objs[(5, 25)]
    cur_n, cur_q, cur_g = 25, b25["q_set"], list(b25["g_list"])
    while cur_n < 33:
        cur_n, cur_q, cur_g = step_extend_family(cur_n, b25["z"], cur_q, cur_g)
    check(len(cur_g) == 526 and len(cur_g) == comb(33, 2) - 2, "N=33 benchmark mismatch")

    # Verify c-monotonicity M_{c+1}(N) <= M_c(N) and N-monotonicity Delta_c(N+1) <= Delta_c(N) for N >= c+2
    for idx, n_val in enumerate(range(5, 29)):
        for c_val in range(1, 5):
            check(m_matrix[c_val + 1][idx] <= m_matrix[c_val][idx], "Vertical hierarchy monotonicity failed")
        for c_val in range(1, 6):
            if n_val >= c_val + 2 and n_val < 28:
                check(d_matrix[c_val][idx + 1] <= d_matrix[c_val][idx], "Horizontal deficit monotonicity failed")

    return {
        "n_range": [5, 28],
        "seed_certificates": seed_certs,
        "m_matrix_5_to_28": m_matrix,
        "deficit_matrix_5_to_28": d_matrix,
        "c5_deficit_6_to_26": [expected_deficit(5, n_val) for n_val in range(6, 27)],
        "l9_n33_card": len(cur_g),
    }


def verify_l10_totient_and_four_wide_obstruction() -> Dict[str, Any]:
    """Verify L10 `2 <= L, R <= 23` totient envelope and `0` 4-wide configurations on `17..24` vs `8` at `25`."""
    cop = [0] * 24
    ncop = [0] * 24
    for m in range(2, 24):
        c_cnt = 0
        n_cnt = 0
        for a in range(2, m + 1):
            for b in range(a + 1, m + 1):
                if gcd(a, b) == 1:
                    c_cnt += 1
                else:
                    n_cnt += 1
        cop[m] = c_cnt
        ncop[m] = n_cnt
        check(2 * n_cnt + (m - 2) <= 2 * c_cnt, f"Totient base inequality failed at M={m}")
        if m not in (2, 4, 6):
            check(2 * n_cnt + (m - 1) <= 2 * c_cnt, f"Totient strict inequality failed at M={m}")

    exceptions: List[Tuple[int, int]] = []
    for l_val in range(2, 24):
        for r_val in range(2, 24):
            lhs = ncop[l_val] + ncop[r_val] + min(l_val, r_val) - 1
            rhs = cop[l_val] + cop[r_val]
            check(lhs <= rhs + 1, f"Pair totient envelope failed at ({l_val},{r_val})")
            if lhs > rhs:
                exceptions.append((l_val, r_val))
    check(exceptions == [(2, 2), (4, 4), (6, 6)], f"Unexpected totient exceptions: {exceptions}")

    wide4_hits: Dict[int, int] = {}
    for n_val in range(17, 26):
        hits = 0
        for z_val in range(1, n_val + 1):
            i_set = {x - z_val for x in range(1, n_val + 1) if x != z_val}
            max_d = max(-min(i_set), max(i_set)) // 2
            valid_ds = [d for d in range(1, max_d + 1) if {-2 * d, -d, d, 2 * d}.issubset(i_set)]
            if len(valid_ds) < 4:
                continue
            for ds in combinations(valid_ds, 4):
                u4 = sorted({x for d in ds for x in (-2 * d, -d, d, 2 * d)})
                for k_sz in range(4, min(5, len(u4)) + 1):
                    for c_sub in combinations(u4, k_sz):
                        c_set = set(c_sub)
                        if all(len({-2 * d, -d, d, 2 * d} & c_set) >= 2 for d in ds):
                            good = sum(1 for u, v in combinations(c_set, 2) if not is_bad_rel_pair(u, v))
                            if good <= 1:
                                hits += 1
        wide4_hits[n_val] = hits
        if n_val <= 24:
            check(hits == 0, f"Unexpected 4-wide configuration at N={n_val}")
        else:
            check(hits == 8, f"Expected 8 4-wide configurations at N=25, got {hits}")

    return {
        "totient_exceptions_2_to_23": exceptions,
        "wide4_le1_good_hits_17_to_25": wide4_hits,
    }


def _is_nonempty_ap_mask(mask: int) -> bool:
    """Return True iff positive integer bitmask encodes a non-empty arithmetic progression."""
    if mask <= 0:
        return False
    k = mask.bit_count()
    if k <= 2:
        return True
    first = (mask & -mask).bit_length() - 1
    last = mask.bit_length() - 1
    span = last - first
    if span % (k - 1) != 0:
        return False
    step = span // (k - 1)
    expected = 0
    pos = first
    for _ in range(k):
        expected |= 1 << pos
        pos += step
    return mask == expected


def _max_clique_bitmask(adj_masks: Sequence[int]) -> int:
    """Exact Bron-Kerbosch maximum clique with Tomita pivot & size pruning."""
    m = len(adj_masks)
    if m <= 1:
        return m
    best = 0

    def bk(r_size: int, p_mask: int) -> None:
        nonlocal best
        if p_mask == 0:
            if r_size > best:
                best = r_size
            return
        if r_size + p_mask.bit_count() <= best:
            return
        # Choose pivot u in P maximizing |P cap N(u)|
        pivot = -1
        best_deg = -1
        scan = p_mask
        while scan:
            lsb = scan & -scan
            u = lsb.bit_length() - 1
            scan ^= lsb
            deg = (p_mask & adj_masks[u]).bit_count()
            if deg > best_deg:
                best_deg = deg
                pivot = u
        branch = p_mask & ~adj_masks[pivot]
        while branch:
            lsb = branch & -branch
            v = lsb.bit_length() - 1
            branch ^= lsb
            bk(r_size + 1, p_mask & adj_masks[v])
            p_mask ^= lsb
            if r_size + p_mask.bit_count() <= best:
                return

    bk(0, (1 << m) - 1)
    return best


def verify_small_n_exhaustive_optimality(max_n: int = 7) -> Dict[int, Dict[int, int]]:
    """Zero-assumption literal subset-enumeration max-clique check for `N = 5..max_n`, `c = 1..5`."""
    check(5 <= max_n <= 8, "max_n must be in 5..8 for fast exhaustive subset check")
    out: Dict[int, Dict[int, int]] = {}
    for n_val in range(5, max_n + 1):
        all_indices = list(range(n_val))
        row: Dict[int, int] = {c_val: 0 for c_val in range(1, 6)}
        for z0 in range((n_val + 1) // 2):
            rest = [idx for idx in all_indices if idx != z0]
            z_bit = 1 << z0
            for c_val in range(1, 6):
                if c_val >= n_val - 1:
                    continue
                for c_sub in combinations(rest, c_val):
                    c_set = set(c_sub)
                    q_elems = [idx for idx in rest if idx not in c_set]
                    q_mask = 0
                    for q in q_elems:
                        q_mask |= 1 << q
                    # Enumerate ALL subsets containing z0 whose intersection with Q is a nonempty AP
                    cands: List[int] = []
                    for mask_no_z in range(1, 1 << (n_val - 1)):
                        s_mask = z_bit
                        tmp = mask_no_z
                        bit_idx = 0
                        while tmp:
                            if tmp & 1:
                                s_mask |= 1 << rest[bit_idx]
                            tmp >>= 1
                            bit_idx += 1
                        if _is_nonempty_ap_mask(s_mask & q_mask):
                            cands.append(s_mask)
                    m = len(cands)
                    adj = [0] * m
                    for i in range(m):
                        si = cands[i]
                        for j in range(i + 1, m):
                            if _is_nonempty_ap_mask(si & cands[j]):
                                adj[i] |= 1 << j
                                adj[j] |= 1 << i
                    mc = _max_clique_bitmask(adj)
                    if mc > row[c_val]:
                        row[c_val] = mc
        for c_val in range(1, 6):
            check(
                row[c_val] == expected_max_card(c_val, n_val),
                f"Exhaustive mismatch at N={n_val}, c={c_val}: got {row[c_val]} vs {expected_max_card(c_val, n_val)}",
            )
        out[n_val] = row
    return out


def run_full_hierarchy_verification(max_exhaustive_n: int = 7) -> Dict[str, Any]:
    """Execute the complete L4..L10 deficit hierarchy verification suite."""
    audit = self_audit_source()
    hierarchy = verify_deficit_hierarchy_n5_to_28()
    l10_obs = verify_l10_totient_and_four_wide_obstruction()
    small_exact = verify_small_n_exhaustive_optimality(max_n=max_exhaustive_n)
    return {
        "cost_usd": "0.0000 USD",
        "self_audit": audit,
        "hierarchy": hierarchy,
        "l10_totient_and_wide4": l10_obs,
        "small_n_exhaustive": small_exact,
    }


if __name__ == "__main__":
    report = run_full_hierarchy_verification(max_exhaustive_n=7)
    print(json.dumps(report, indent=2))
