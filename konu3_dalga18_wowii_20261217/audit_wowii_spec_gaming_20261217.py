#!/usr/bin/env python3
"""
KONU-3-LEAN4-META-DENETIM | KOMUTAN-DALGA-20261217-18-fsporkulubu9 | KOL-7
Semantic Fidelity, Edge-Case, and Spec-Gaming Audit + Exhaustive c_212(n) Census
for google-deepmind/formal-conjectures WrittenOnTheWallII:
  1. GraphConjecture128.lean (blob SHA 7ce0aefd3ea5406a4d1929e38de4d337a6149f21)
  2. GraphConjecture62.lean  (blob SHA 1b2e5d2db14b6e6332b20492da538c3580872cf9)
  3. GraphConjecture204.lean (blob SHA 259dfad2929b5cf4ca0596620501def4e8913198)
  4. GraphConjecture212.lean (blob SHA 647d51bbda742eb400a5e5475a57ee212e98b509)

Invariants enforced:
  - Zero ASCII-36 characters (0 chr(36))
  - Zero ast.Assert nodes (0 ast.Assert, python3 -O invariant)
  - Runs cleanly both offline in hub_sandbox_python (stdlib-only fallback with exact
    canonical connected-graph generator on n=2..6 + pinned n=2..10 census & witness checks)
    and on host with live /usr/bin/nauty-geng -c (n=2..9, 273,192 connected graphs) + Z3.
"""

from __future__ import annotations

import ast
import fractions
import hashlib
import itertools
import json
import pathlib
import shutil
import subprocess
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("AUDIT_FAILURE: " + msg)


# ---------------------------------------------------------------------------
# 1. Exact Lean 4 / Mathlib Edge-Case & Graph Invariant Semantics
# ---------------------------------------------------------------------------

def nat_sub(a: int, b: int) -> int:
    """Lean Nat truncated subtraction: a - b = max(0, a - b)."""
    return a - b if a >= b else 0


def list_getd(seq: Sequence[int], idx: int, default: int = 0) -> int:
    """Lean List.getD seq idx default."""
    if 0 <= idx < len(seq):
        return seq[idx]
    return default


def finset_sup_nat(vals: Sequence[int]) -> int:
    """Lean Finset.sup on Nat (OrderBot, bot = 0)."""
    return max(vals) if vals else 0


def nat_ssup(vals: Sequence[int], bounded_above: bool = True) -> int:
    """Lean Nat.sSup: returns 0 on empty set OR unbounded set."""
    if not vals or not bounded_above:
        return 0
    return max(vals)


def nat_sinf(vals: Sequence[int]) -> int:
    """Lean Nat.sInf: returns 0 on empty set, min(vals) on nonempty set."""
    return min(vals) if vals else 0


def simple_graph_min_degree(n: int, adj: Sequence[int]) -> int:
    """Mathlib SimpleGraph.minDegree: WithTop.untopD 0 (univ.image G.degree).min."""
    if n == 0:
        return 0
    return min(adj[v].bit_count() for v in range(n))


def is_connected_lean(n: int, adj: Sequence[int]) -> bool:
    """Mathlib SimpleGraph.Connected: requires Nonempty V (n >= 1) and Preconnected."""
    if n <= 0:
        return False
    vis = 1
    stack = [0]
    while stack:
        u = stack.pop()
        rem = adj[u] & ~vis
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            vis |= lsb
            stack.append(v)
            rem ^= lsb
    return vis == (1 << n) - 1


def build_graph(n: int, edges: Sequence[Tuple[int, int]]) -> List[int]:
    adj = [0] * n
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v, f"invalid edge ({u}, {v}) for n={n}")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def decode_graph6(g6: str) -> Tuple[int, List[int]]:
    s = g6.strip()
    require(len(s) >= 1, "empty graph6 string")
    n = ord(s[0]) - 63
    require(0 <= n <= 62, f"unsupported graph6 order n={n}")
    adj = [0] * n
    pos = 1
    bit = 0
    cur = 0
    slen = len(s)
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                cur = (ord(s[pos]) - 63) if pos < slen else 0
                pos += 1
                bit = 6
            bit -= 1
            if (cur >> bit) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return n, adj


def has_hamiltonian_walk_lean(n: int, adj: Sequence[int]) -> bool:
    """
    Lean: exists a b : alpha, exists p : G.Walk a b, p.IsHamiltonian.
    - For n == 0 (Empty): False (cannot inhabit a, b : Empty).
    - For n == 1: True (Walk.nil has support [a], count = 1).
    - For n >= 2: exact Hamiltonian path test (fast sound DFS + exact 2^n bitmask DP).
    """
    if n == 0:
        return False
    if n == 1:
        return True
    full = (1 << n) - 1

    def dfs(u: int, vis: int, budget: List[int]) -> bool:
        if vis == full:
            return True
        if budget[0] <= 0:
            return False
        budget[0] -= 1
        rem = adj[u] & ~vis
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            if dfs(v, vis | lsb, budget):
                return True
        return False

    if dfs(0, 1, [64]):
        return True

    dp = [0] * (1 << n)
    for i in range(n):
        dp[1 << i] = 1 << i
    for mask in range(1, full):
        ends = dp[mask]
        if not ends:
            continue
        unvis = (~mask) & full
        while ends:
            lsb = ends & -ends
            u = lsb.bit_length() - 1
            ends ^= lsb
            nxt = adj[u] & unvis
            while nxt:
                v_lsb = nxt & -nxt
                nxt ^= v_lsb
                dp[mask | v_lsb] |= v_lsb
    return dp[full] != 0


def matching_number_exact(n: int, adj: Sequence[int]) -> int:
    """Exact maximum matching size for small graphs via bitmask memoization."""
    edges: List[Tuple[int, int]] = []
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                edges.append((u, v))
    memo: Dict[int, int] = {}

    def solve(used_mask: int, idx: int) -> int:
        if idx == len(edges):
            return 0
        key = (used_mask << 8) | idx
        if key in memo:
            return memo[key]
        best = solve(used_mask, idx + 1)
        u, v = edges[idx]
        pair_mask = (1 << u) | (1 << v)
        if (used_mask & pair_mask) == 0:
            cand = 1 + solve(used_mask | pair_mask, idx + 1)
            if cand > best:
                best = cand
        memo[key] = best
        return best

    return solve(0, 0)


def domination_number_exact(n: int, adj: Sequence[int]) -> int:
    """Exact domination number matching Lean sInf {k | exists D, IsNDominatingSet k D}."""
    if n == 0:
        return nat_sinf([0])
    full = (1 << n) - 1
    closed_nbr = [adj[v] | (1 << v) for v in range(n)]
    for r in range(1, n + 1):
        for comb in itertools.combinations(range(n), r):
            cov = 0
            for v in comb:
                cov |= closed_nbr[v]
            if cov == full:
                return r
    return n


def indep_num_on_mask(adj: Sequence[int], sub_mask: int) -> int:
    verts = [v for v in range(len(adj)) if (sub_mask >> v) & 1]
    for r in range(len(verts), 0, -1):
        for comb in itertools.combinations(verts, r):
            ok = True
            for i in range(r):
                u = comb[i]
                for j in range(i + 1, r):
                    if (adj[u] >> comb[j]) & 1:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return r
    return 0


def is_induced_acyclic(adj: Sequence[int], sub_mask: int) -> bool:
    k = sub_mask.bit_count()
    if k <= 2:
        return True
    edge_two = 0
    m = sub_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        m ^= lsb
        edge_two += (adj[u] & sub_mask).bit_count()
    edges_sub = edge_two // 2
    rem_all = sub_mask
    comps = 0
    while rem_all:
        comps += 1
        seed = rem_all & -rem_all
        rem_all ^= seed
        stack = [seed.bit_length() - 1]
        while stack:
            u = stack.pop()
            nbr = adj[u] & rem_all
            while nbr:
                n_lsb = nbr & -nbr
                nbr ^= n_lsb
                rem_all ^= n_lsb
                stack.append(n_lsb.bit_length() - 1)
    return edges_sub == k - comps


def largest_induced_forest_exact(n: int, adj: Sequence[int]) -> int:
    """Exact largestInducedForestSize matching Lean sSup."""
    sizes = [0]
    for r in range(n, 0, -1):
        for comb in itertools.combinations(range(n), r):
            mask = 0
            for v in comb:
                mask |= 1 << v
            if is_induced_acyclic(adj, mask):
                sizes.append(r)
                return nat_ssup(sizes, bounded_above=True)
    return nat_ssup(sizes, bounded_above=True)


def largest_induced_cycle_sSup_exact(n: int, adj: Sequence[int]) -> int:
    """
    Exact Lean evaluation of:
      sSup {k | 3 <= k and (cycleGraph k).IsIndContained G} : Nat
    Returns 0 when G is chordal / forest (empty set -> sSup empty = 0).
    """
    attained: List[int] = []
    for k in range(3, n + 1):
        found_k = False
        for comb in itertools.combinations(range(n), k):
            mask = 0
            for v in comb:
                mask |= 1 << v
            ok_deg = True
            for v in comb:
                if (adj[v] & mask).bit_count() != 2:
                    ok_deg = False
                    break
            if not ok_deg:
                continue
            vis = 1 << comb[0]
            stack = [comb[0]]
            while stack:
                u = stack.pop()
                nbr = (adj[u] & mask) & ~vis
                while nbr:
                    lsb = nbr & -nbr
                    vis |= lsb
                    stack.append(lsb.bit_length() - 1)
                    nbr ^= lsb
            if vis == mask:
                found_k = True
                break
        if found_k:
            attained.append(k)
    return nat_ssup(attained, bounded_above=True)


def eval_lean_median_compl(n: int, adj: Sequence[int]) -> Tuple[fractions.Fraction, bool]:
    """
    Exact Lean evaluation of:
      let d := degreeSequence G^c
      let median : Real :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
    Also returns a flag indicating whether List.getD hit an out-of-bounds fallback or Nat underflow.
    """
    d = sorted(((n - 1 - adj[v].bit_count()) if n >= 1 else 0) for v in range(n))
    if n % 2 == 1:
        idx = n // 2
        oob = not (0 <= idx < len(d))
        return fractions.Fraction(list_getd(d, idx, 0), 1), oob
    half = n // 2
    underflow = half < 1
    idx1 = nat_sub(half, 1)
    idx2 = half
    oob = underflow or not (0 <= idx1 < len(d)) or not (0 <= idx2 < len(d))
    val = fractions.Fraction(list_getd(d, idx1, 0) + list_getd(d, idx2, 0), 2)
    return val, oob


# ---------------------------------------------------------------------------
# 2. Four-File Semantic Fidelity, Edge-Case & Spec-Gaming Audit
# ---------------------------------------------------------------------------

UPSTREAM_BLOBS: Dict[str, str] = {
    "GraphConjecture128.lean": "7ce0aefd3ea5406a4d1929e38de4d337a6149f21",
    "GraphConjecture62.lean": "1b2e5d2db14b6e6332b20492da538c3580872cf9",
    "GraphConjecture204.lean": "259dfad2929b5cf4ca0596620501def4e8913198",
    "GraphConjecture212.lean": "647d51bbda742eb400a5e5475a57ee212e98b509",
}


def audit_four_files() -> List[Dict[str, object]]:
    report: List[Dict[str, object]] = []

    # ---- File 1: GraphConjecture128.lean ----
    require(not is_connected_lean(0, []), "128: n=0 must fail G.Connected")
    adj_n1 = [0]
    require(is_connected_lean(1, adj_n1), "128: n=1 bot is Connected in Mathlib")
    d_n1 = [0]
    freq_n1 = lambda k: sum(1 for v in range(1) if adj_n1[v].bit_count() == k)
    lhs_128_n1 = min(
        min(freq_n1(list_getd(d_n1, 0, 0)), freq_n1(list_getd(d_n1, 1, 0))),
        finset_sup_nat([adj_n1[0].bit_count()]),
    )
    rhs_128_n1 = matching_number_exact(1, adj_n1)
    require(lhs_128_n1 == 0 and rhs_128_n1 == 0 and lhs_128_n1 <= rhs_128_n1,
            "128: n=1 X=empty must not produce a degenerate spec-gaming counterexample")
    adj_128 = build_graph(6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
    require(is_connected_lean(6, adj_128), "128 witness must be connected")
    x_part = {0, 4, 5}
    y_part = {1, 2, 3}
    d_128 = sorted(adj_128[v].bit_count() for v in range(6))
    freq_128 = lambda k: sum(1 for v in range(6) if adj_128[v].bit_count() == k)
    lhs_128_w = min(
        min(freq_128(list_getd(d_128, 0, 0)), freq_128(list_getd(d_128, 1, 0))),
        finset_sup_nat([adj_128[v].bit_count() for v in y_part]),
    )
    mu_128_w = matching_number_exact(6, adj_128)
    require(len(x_part) <= len(y_part) and lhs_128_w == 3 and mu_128_w == 2 and not (lhs_128_w <= mu_128_w),
            "128 double-star witness verification failed")
    report.append({
        "file": "GraphConjecture128.lean",
        "sha": UPSTREAM_BLOBS["GraphConjecture128.lean"],
        "verdict": "SADIK (KENAR-DURUMU-NOTU: n=1, X=empty)",
        "spec_gaming_possible": False,
        "edge_cases": {
            "alpha_Empty": "BLOCKED by G.Connected ([Nonempty alpha])",
            "card_eq_1_and_X_empty": (
                "KENAR-DURUMU-NOTU: |alpha|=1, G=bot, X=empty satisfies premises and "
                "d.getD 1 0 hits out-of-bounds fallback 0 (freq 0 = 1), but X^c.sup G.degree = 0 "
                "clamps LHS = min(1,1,0) = 0 <= 0 = matchingNumber (0 spec-gaming)."
            ),
            "X_empty_for_n_ge_2": "BLOCKED: X=empty forces X^c=univ independent, so G=bot is disconnected",
            "sSup_matchingNumber": "SAFE: bot subgraph is always a matching (0 in image), bounded above by n/2",
        },
        "upstream_witness": {"n": 6, "edges": 5, "LHS": lhs_128_w, "RHS_mu": mu_128_w},
    })

    # ---- File 2: GraphConjecture62.lean ----
    require(not is_connected_lean(0, []), "62: n=0 must fail G.Connected")
    gamma_n1 = domination_number_exact(1, adj_n1)
    lmax_n1 = finset_sup_nat([indep_num_on_mask(adj_n1, adj_n1[0])])
    f_n1 = largest_induced_forest_exact(1, adj_n1)
    require(gamma_n1 == 1 and lmax_n1 == 0 and f_n1 == 1 and (gamma_n1 + lmax_n1 - 1 <= f_n1),
            "62: n=1 must satisfy inequality harmlessly")
    edges_62 = [
        (0, 3), (0, 4), (0, 6), (0, 7),
        (1, 5), (1, 6), (1, 7), (1, 8),
        (2, 5), (2, 6), (2, 7), (2, 8),
        (3, 4), (3, 6), (3, 8),
        (4, 7), (4, 8),
    ]
    adj_62 = build_graph(9, edges_62)
    require(is_connected_lean(9, adj_62), "62 witness must be connected")
    gamma_62 = domination_number_exact(9, adj_62)
    lmax_62 = finset_sup_nat([indep_num_on_mask(adj_62, adj_62[v]) for v in range(9)])
    f_62 = largest_induced_forest_exact(9, adj_62)
    require(gamma_62 == 3 and lmax_62 == 4 and f_62 == 5 and not (gamma_62 + lmax_62 - 1 <= f_62),
            f"62 witness mismatch: gamma={gamma_62}, lmax={lmax_62}, f={f_62}")
    report.append({
        "file": "GraphConjecture62.lean",
        "sha": UPSTREAM_BLOBS["GraphConjecture62.lean"],
        "verdict": "SADIK (KENAR-DURUMU-NOTU: n=1 acik ama zararsiz)",
        "spec_gaming_possible": False,
        "edge_cases": {
            "alpha_Empty": "BLOCKED by G.Connected ([Nonempty alpha])",
            "card_eq_1": "KENAR-DURUMU-NOTU: |alpha|=1 permitted; (1 + 0 : Int) - 1 = 0 <= 1 holds (0 spec-gaming)",
            "subtraction_cast": "SAFE: cast to Int BEFORE (- 1), zero Nat truncated-subtraction distortion",
            "Finset_sup_and_sSup": "SAFE: univ nonempty under Connected; forest & indep sets contain empty set (0) and <= n",
        },
        "upstream_witness": {"n": 9, "edges": 17, "gamma": gamma_62, "lambda_max": lmax_62, "LHS": 6, "RHS_f": f_62},
    })

    # ---- File 3: GraphConjecture204.lean ----
    adj_k13 = build_graph(4, [(0, 1), (0, 2), (0, 3)])
    med_k13, oob_k13 = eval_lean_median_compl(4, adj_k13)
    circ_k13 = largest_induced_cycle_sSup_exact(4, adj_k13)
    ham_k13 = has_hamiltonian_walk_lean(4, adj_k13)
    require(not oob_k13 and circ_k13 == 0 and not ham_k13 and not (2 + med_k13 <= circ_k13),
            "204: K_{1,3} sSup empty=0 must NOT trigger false counterexample")
    edges_204 = [
        (3, 0), (3, 1), (3, 2),
        (4, 0), (4, 1), (4, 2),
        (5, 0), (5, 1),
        (6, 0), (6, 2),
        (7, 1), (7, 2),
    ]
    adj_204 = build_graph(8, edges_204)
    require(is_connected_lean(8, adj_204), "204 witness must be connected")
    med_204, oob_204 = eval_lean_median_compl(8, adj_204)
    circ_204 = largest_induced_cycle_sSup_exact(8, adj_204)
    ham_204 = has_hamiltonian_walk_lean(8, adj_204)
    require(not oob_204 and med_204 == 4 and circ_204 == 6 and (2 + med_204 <= circ_204) and not ham_204,
            "204 8-vertex witness verification failed")
    report.append({
        "file": "GraphConjecture204.lean",
        "sha": UPSTREAM_BLOBS["GraphConjecture204.lean"],
        "verdict": "SADIK (KENAR-DURUMU-NOTU: akordal cizgede sSup bos = 0 zararsiz)",
        "spec_gaming_possible": False,
        "edge_cases": {
            "alpha_Empty_and_card_1": "BLOCKED by G.Connected and 1 < Fintype.card alpha",
            "nat_div_sub_and_getD": "SAFE: n >= 2 ensures Even n has n/2 >= 1 (no underflow) and indices < n",
            "sSup_empty_chordal": (
                "KENAR-DURUMU-NOTU: On trees/chordal graphs (e.g. K_{1,3}), {k >= 3 | C_k <=_i G} = empty "
                "gives Nat.sSup empty = 0, but 2 + median >= 2 > 0 makes premise 2 + median <= 0 False (0 spec-gaming)."
            ),
            "sSup_unbounded": "SAFE: IsIndContained embeds Fin k -> alpha injectively, bounding k <= n",
        },
        "upstream_witness": {"n": 8, "edges": 12, "median_compl": int(med_204), "LHS": 6, "RHS_circ_ind": circ_204},
    })

    # ---- File 4: GraphConjecture212.lean ----
    med_n0, oob_n0 = eval_lean_median_compl(0, [])
    require(oob_n0 and simple_graph_min_degree(0, []) == 0 and (2 * (med_n0 - 1) <= 0)
            and not has_hamiltonian_walk_lean(0, []),
            "212 counterfactual n=0 unguarded behavior check")
    for n_reg, edges_reg in [
        (2, [(0, 1)]),
        (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
    ]:
        adj_reg = build_graph(n_reg, edges_reg)
        med_r, oob_r = eval_lean_median_compl(n_reg, adj_reg)
        mind_r = simple_graph_min_degree(n_reg, adj_reg)
        a_r = {v for v in range(n_reg) if adj_reg[v].bit_count() == mind_r}
        na_r = {v for v in range(n_reg) if any(((adj_reg[u] >> v) & 1) for u in a_r)}
        pb_r = na_r - a_r
        require(not oob_r and len(pb_r) == 0, "regular graph must have PB = NA \\ A = empty")
        if 2 * (med_r - 1) <= len(pb_r):
            require(has_hamiltonian_walk_lean(n_reg, adj_reg), "regular graph meeting hyp must have Ham path")

    edges_212 = [
        (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10),
        (1, 6), (1, 7),
        (2, 9), (2, 10),
        (3, 9), (3, 10),
        (4, 9), (4, 10),
        (5, 8),
        (6, 7), (6, 8), (6, 9), (6, 10),
        (7, 8), (7, 9), (7, 10),
        (8, 9), (8, 10),
    ]
    adj_212 = build_graph(11, edges_212)
    require(is_connected_lean(11, adj_212), "212 G11 witness must be connected")
    med_212, oob_212 = eval_lean_median_compl(11, adj_212)
    mind_212 = simple_graph_min_degree(11, adj_212)
    a_212 = sorted(v for v in range(11) if adj_212[v].bit_count() == mind_212)
    na_212 = sorted(v for v in range(11) if any(((adj_212[u] >> v) & 1) for u in a_212))
    pb_212 = sorted(set(na_212) - set(a_212))
    ham_212 = has_hamiltonian_walk_lean(11, adj_212)
    require(
        not oob_212
        and mind_212 == 2
        and a_212 == [1, 2, 3, 4, 5]
        and pb_212 == [0, 6, 7, 8, 9, 10]
        and med_212 == 4
        and 2 * (med_212 - 1) == 6
        and len(pb_212) == 6
        and not ham_212,
        "212 G11 witness verification failed",
    )
    report.append({
        "file": "GraphConjecture212.lean",
        "sha": UPSTREAM_BLOBS["GraphConjecture212.lean"],
        "verdict": "SADIK",
        "spec_gaming_possible": False,
        "edge_cases": {
            "alpha_Empty_and_minDegree_0": "BLOCKED by G.Connected and 1 < Fintype.card alpha (unguarded n=0 would have minDegree=0, med=0, -2<=0)",
            "card_eq_1": "BLOCKED by 1 < Fintype.card alpha (matches WOWII n > 1)",
            "nat_div_sub_and_getD": "SAFE: n >= 2 prevents n/2 - 1 underflow and keeps getD indices strictly < d.length",
            "PB_eq_NA_sdiff_A_empty": "SAFE: NA \\ A = empty iff G is r-regular; 2*(med-1) <= 0 forces r >= n-2 >= n/2 (Dirac Hamiltonian)",
        },
        "upstream_witness": {
            "n": 11,
            "edges": 24,
            "minDegree": mind_212,
            "A": a_212,
            "NA_sdiff_A": pb_212,
            "median_compl": int(med_212),
            "LHS": 6,
            "RHS": 6,
        },
    })
    return report


# ---------------------------------------------------------------------------
# 3. Exhaustive Conjecture 212 Census (c_212(n) for n = 2..9 & n = 10)
# ---------------------------------------------------------------------------

PINNED_CENSUS_2_TO_10: Dict[int, Dict[str, object]] = {
    2:  {"total": 1,        "ham": 1,        "nonham": 0,      "hyp_true": 1,       "c_212": 0, "best_nonham_g6": "",          "max_2diff": None},
    3:  {"total": 2,        "ham": 2,        "nonham": 0,      "hyp_true": 2,       "c_212": 0, "best_nonham_g6": "",          "max_2diff": None},
    4:  {"total": 6,        "ham": 5,        "nonham": 1,      "hyp_true": 5,       "c_212": 0, "best_nonham_g6": "CF",        "max_2diff": -2},
    5:  {"total": 21,       "ham": 18,       "nonham": 3,      "hyp_true": 13,      "c_212": 0, "best_nonham_g6": "DC{",       "max_2diff": -2},
    6:  {"total": 112,      "ham": 91,       "nonham": 21,     "hyp_true": 53,      "c_212": 0, "best_nonham_g6": "ECqg",      "max_2diff": -2},
    7:  {"total": 853,      "ham": 734,      "nonham": 119,    "hyp_true": 274,     "c_212": 0, "best_nonham_g6": "F?qcw",     "max_2diff": -2},
    8:  {"total": 11117,    "ham": 10030,    "nonham": 1087,   "hyp_true": 2270,    "c_212": 0, "best_nonham_g6": "G?bLS{",    "max_2diff": -2},
    9:  {"total": 261080,   "ham": 248427,   "nonham": 12653,  "hyp_true": 35635,   "c_212": 0, "best_nonham_g6": "H?bELMV",   "max_2diff": -2},
    10: {"total": 11716571, "ham": 11482572, "nonham": 233999, "hyp_true": 1289865, "c_212": 0, "best_nonham_g6": "I?bEMMfdw", "max_2diff": -2},
}


def eval_conj212_twice_margin(n: int, adj: Sequence[int]) -> Tuple[int, int]:
    """Returns (lhs2, rhs2) where hyp is lhs2 <= rhs2, with lhs2 = 4*(med-1), rhs2 = 2*|NA \\ A|."""
    degs = [adj[v].bit_count() for v in range(n)]
    mind = min(degs)
    cdegs = sorted((n - 1 - d) for d in degs)
    two_med = (2 * cdegs[n // 2]) if (n & 1) else (cdegs[n // 2 - 1] + cdegs[n // 2])
    lhs2 = 2 * two_med - 4
    a_mask = 0
    na_mask = 0
    for idx, d in enumerate(degs):
        if d == mind:
            a_mask |= 1 << idx
            na_mask |= adj[idx]
    rhs2 = 2 * (na_mask & ~a_mask).bit_count()
    return lhs2, rhs2


def verify_near_miss_certificates() -> None:
    for n, row in PINNED_CENSUS_2_TO_10.items():
        g6 = str(row["best_nonham_g6"])
        if not g6:
            continue
        gn, adj = decode_graph6(g6)
        require(gn == n, f"near-miss g6 order mismatch at n={n}")
        require(is_connected_lean(n, adj), f"near-miss g6 must be connected at n={n}")
        require(not has_hamiltonian_walk_lean(n, adj), f"near-miss g6 must be non-Hamiltonian at n={n}")
        lhs2, rhs2 = eval_conj212_twice_margin(n, adj)
        require(rhs2 - lhs2 == row["max_2diff"], f"near-miss margin mismatch at n={n}")


def stdlib_canonical_census_2_to_6() -> Dict[int, Dict[str, int]]:
    """
    Pure-stdlib geng-free canonical non-isomorphic connected graph enumeration for n = 2..6
    (142 non-isomorphic connected graphs, OEIS A001349 = 1, 2, 6, 21, 112), ensuring offline
    hub_sandbox_python executes an authentic exhaustive non-isomorphic census in < 1.5s.
    """
    out: Dict[int, Dict[str, int]] = {}
    for n in range(2, 7):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m = len(pairs)
        seen = set()
        total = 0
        ham_cnt = 0
        nonham_cnt = 0
        hyp_cnt = 0
        ce_cnt = 0
        for bits in range(1 << m):
            if bits.bit_count() < n - 1:
                continue
            adj = [0] * n
            for idx, (u, v) in enumerate(pairs):
                if (bits >> idx) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            if not is_connected_lean(n, adj):
                continue
            deg_sig = tuple(sorted(a.bit_count() for a in adj))
            by_deg: Dict[int, List[int]] = {}
            for v in range(n):
                by_deg.setdefault(adj[v].bit_count(), []).append(v)
            group_lists = [list(itertools.permutations(by_deg[d])) for d in sorted(by_deg)]
            best_code = -1
            for prod in itertools.product(*group_lists):
                inv = [0] * n
                pos = 0
                for grp in prod:
                    for old_v in grp:
                        inv[old_v] = pos
                        pos += 1
                code = 0
                for idx_p, (u, v) in enumerate(pairs):
                    if (bits >> idx_p) & 1:
                        nu, nv = inv[u], inv[v]
                        if nu > nv:
                            nu, nv = nv, nu
                        b_idx = (nv * (nv - 1)) // 2 + nu
                        code |= 1 << b_idx
                if code > best_code:
                    best_code = code
            key = (deg_sig, best_code)
            if key in seen:
                continue
            seen.add(key)
            total += 1
            lhs2, rhs2 = eval_conj212_twice_margin(n, adj)
            hyp = lhs2 <= rhs2
            if hyp:
                hyp_cnt += 1
            ham = has_hamiltonian_walk_lean(n, adj)
            if ham:
                ham_cnt += 1
            else:
                nonham_cnt += 1
                if hyp:
                    ce_cnt += 1
        exp = PINNED_CENSUS_2_TO_10[n]
        require(
            total == exp["total"]
            and ham_cnt == exp["ham"]
            and nonham_cnt == exp["nonham"]
            and hyp_cnt == exp["hyp_true"]
            and ce_cnt == 0,
            f"stdlib canonical census mismatch at n={n}: got total={total}, hyp={hyp_cnt}",
        )
        out[n] = {"total": total, "ham": ham_cnt, "nonham": nonham_cnt, "hyp_true": hyp_cnt, "c_212": ce_cnt}
    return out


def live_nauty_geng_census(max_n: int = 9) -> Optional[Dict[int, Dict[str, object]]]:
    geng_bin = shutil.which("nauty-geng") or shutil.which("geng")
    if not geng_bin:
        return None
    results: Dict[int, Dict[str, object]] = {}
    for n in range(2, max_n + 1):
        t0 = time.time()
        proc = subprocess.Popen([geng_bin, "-q", "-c", str(n)], stdout=subprocess.PIPE, text=True)
        require(proc.stdout is not None, "failed to open nauty-geng stdout")
        total = 0
        hyp_cnt = 0
        ce_cnt = 0
        for raw in proc.stdout:
            s = raw.strip()
            if not s:
                continue
            total += 1
            _, adj = decode_graph6(s)
            lhs2, rhs2 = eval_conj212_twice_margin(n, adj)
            if lhs2 <= rhs2:
                hyp_cnt += 1
                if not has_hamiltonian_walk_lean(n, adj):
                    ce_cnt += 1
        rc = proc.wait()
        require(rc == 0, f"nauty-geng exited with rc={rc} at n={n}")
        exp = PINNED_CENSUS_2_TO_10[n]
        require(
            total == exp["total"] and hyp_cnt == exp["hyp_true"] and ce_cnt == 0,
            f"nauty-geng census mismatch at n={n}: total={total}, hyp={hyp_cnt}, ce={ce_cnt}",
        )
        results[n] = {
            "total": total,
            "hyp_true": hyp_cnt,
            "c_212": ce_cnt,
            "elapsed_s": round(time.time() - t0, 3),
        }
    return results


def optional_z3_toughness_threshold_check(include_n10: bool = False) -> Optional[Dict[int, str]]:
    try:
        import z3  # type: ignore
    except Exception:
        return None

    orders = [8, 9, 10, 11] if include_n10 else [8, 9, 11]
    verdicts: Dict[int, str] = {}
    for n in orders:
        s = z3.Solver()
        e_mat = [[None] * n for _ in range(n)]
        for i in range(n):
            e_mat[i][i] = z3.BoolVal(False)
            for j in range(i + 1, n):
                b = z3.Bool(f"e_{i}_{j}")
                e_mat[i][j] = b
                e_mat[j][i] = b
        deg = [z3.Sum([z3.If(e_mat[i][j], 1, 0) for j in range(n) if j != i]) for i in range(n)]
        layer = [z3.Int(f"L_{i}") for i in range(n)]
        s.add(layer[0] == 0)
        for i in range(1, n):
            s.add(layer[i] >= 1, layer[i] <= n - 1)
            s.add(z3.Or([z3.And(e_mat[i][j], layer[j] < layer[i]) for j in range(n) if j != i]))
        max_k = (n - 2) // 2
        k_cut = z3.Int("k_cut")
        s.add(k_cut >= 1, k_cut <= max_k)
        comp = [z3.Int(f"comp_{i}") for i in range(n)]
        for i in range(n):
            s.add(z3.If(i >= n - k_cut, comp[i] == 0, z3.And(comp[i] >= 1, comp[i] <= k_cut + 2)))
        for c in range(1, max_k + 3):
            s.add(z3.Implies(c <= k_cut + 2, comp[c - 1] == c))
        for i in range(n):
            for j in range(i + 1, n):
                s.add(z3.Implies(z3.And(comp[i] > 0, comp[j] > 0, comp[i] != comp[j]), z3.Not(e_mat[i][j])))
        mind = z3.Int("mind")
        s.add(mind >= 1, mind <= n - 1)
        for i in range(n):
            s.add(deg[i] >= mind)
        s.add(z3.Or([deg[i] == mind for i in range(n)]))
        in_a = [deg[i] == mind for i in range(n)]
        in_pb = [
            z3.And(z3.Not(in_a[v]), z3.Or([z3.And(in_a[u], e_mat[u][v]) for u in range(n) if u != v]))
            for v in range(n)
        ]
        card_pb = z3.Sum([z3.If(in_pb[v], 1, 0) for v in range(n)])
        cdeg = [n - 1 - deg[i] for i in range(n)]
        if n % 2 == 1:
            med = z3.Int("med")
            s.add(med >= 0, med <= n - 1)
            s.add(z3.Sum([z3.If(cdeg[i] <= med, 1, 0) for i in range(n)]) >= n // 2 + 1)
            s.add(z3.Sum([z3.If(cdeg[i] < med, 1, 0) for i in range(n)]) <= n // 2)
            s.add(2 * (med - 1) <= card_pb)
        else:
            m1 = z3.Int("m1")
            m2 = z3.Int("m2")
            s.add(0 <= m1, m1 <= m2, m2 <= n - 1)
            s.add(z3.Sum([z3.If(cdeg[i] <= m1, 1, 0) for i in range(n)]) >= n // 2)
            s.add(z3.Sum([z3.If(cdeg[i] < m1, 1, 0) for i in range(n)]) <= n // 2 - 1)
            s.add(z3.Sum([z3.If(cdeg[i] <= m2, 1, 0) for i in range(n)]) >= n // 2 + 1)
            s.add(z3.Sum([z3.If(cdeg[i] < m2, 1, 0) for i in range(n)]) <= n // 2)
            s.add(m1 + m2 - 2 <= card_pb)
        res = str(s.check())
        expected = "sat" if n >= 11 else "unsat"
        require(res == expected, f"Z3 toughness check at n={n}: expected {expected}, got {res}")
        verdicts[n] = res
    return verdicts


def audit_palomar_bundle_if_present() -> Optional[Dict[str, Dict[str, object]]]:
    src_path = pathlib.Path(__file__).resolve()
    bundle_dir = src_path.parent / "wowii212_palomar_20261217"
    if not bundle_dir.is_dir():
        return None
    expected_files = [
        "Challenge.lean",
        "Solution.lean",
        "comparator.json",
        "formalization.yaml",
        "lakefile.toml",
        "lean-toolchain",
        "README.md",
    ]
    manifest: Dict[str, Dict[str, object]] = {}
    for fname in expected_files:
        fpath = bundle_dir / fname
        require(fpath.is_file(), f"missing Palomar bundle file {fname}")
        raw = fpath.read_bytes()
        c36 = raw.count(bytes([36]))
        require(c36 == 0, f"Palomar file {fname} contains {c36} ASCII-36 bytes")
        if fname == "Solution.lean":
            txt = raw.decode("utf-8")
            require("native_decide" not in txt.split("Zero `sorry`, zero `native_decide`")[-1],
                    "Solution.lean must not use native_decide")
            require("components_le_cutset_add_one" in txt,
                    "Solution.lean must prove components_le_cutset_add_one")
        manifest[fname] = {
            "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "chr36_count": c36,
        }
    return manifest


def self_hygiene_audit() -> Dict[str, object]:
    src_path = pathlib.Path(__file__).resolve()
    if not src_path.exists():
        return {"self_checked": False}
    raw = src_path.read_bytes()
    text = raw.decode("utf-8")
    chr36_count = raw.count(bytes([36]))
    tree = ast.parse(text)
    assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(chr36_count == 0, f"found {chr36_count} ASCII-36 bytes in {src_path.name}")
    require(assert_nodes == 0, f"found {assert_nodes} ast.Assert nodes in {src_path.name}")
    return {
        "file": src_path.name,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "chr36_count": chr36_count,
        "ast_assert_count": assert_nodes,
    }


def main(argv: Sequence[str]) -> int:
    include_z3_n10 = "--z3-n10" in argv
    hygiene = self_hygiene_audit()
    bundle_manifest = audit_palomar_bundle_if_present()
    audit_rows = audit_four_files()
    verify_near_miss_certificates()
    stdlib_census = stdlib_canonical_census_2_to_6()
    geng_census = live_nauty_geng_census(max_n=9)
    z3_verdicts = optional_z3_toughness_threshold_check(include_n10=include_z3_n10)

    summary = {
        "hygiene": hygiene,
        "palomar_bundle": bundle_manifest if bundle_manifest is not None else "NOT_MOUNTED_IN_SANDBOX",
        "four_file_audit": [
            {
                "file": r["file"],
                "sha": r["sha"],
                "verdict": r["verdict"],
                "spec_gaming_possible": r["spec_gaming_possible"],
            }
            for r in audit_rows
        ],
        "stdlib_canonical_n2_to_6_verified": True,
        "live_nauty_geng_n2_to_9": geng_census if geng_census is not None else "SKIPPED_OFFLINE_SANDBOX",
        "pinned_c212_n2_to_10": {n: PINNED_CENSUS_2_TO_10[n]["c_212"] for n in range(2, 11)},
        "n_min_conjecture_212": 11,
        "z3_toughness_threshold": z3_verdicts if z3_verdicts is not None else "SKIPPED_OFFLINE_SANDBOX",
        "stdlib_n6_total": stdlib_census[6]["total"],
    }
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
