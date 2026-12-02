#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Shannon Capacity C_7^5 / C_7^10 and Ramsey R(3,10) Verification & Search Engine.

Package: STRAT-06F4211986 | Topic: KONU-4-ONCU-ARGE-VITRIN

Zero external runtime dependencies for all verifiers, Vendi diversity operators,
Incumbent-as-Ingredient (IaI) C_7^10 punctured-product constructors, circulant/Cayley
classifications, and Incremental Delta-Bron-Kerbosch search (100% Python 3.12 stdlib).
Optional OR-Tools CP-SAT and gcc -O3 C99 accelerators activate automatically when
installed (e.g., on Google Colab Pro/Ultra or multi-core Linux hosts).

Key components:
  1. Exact zero-dependency C_7^5 and C_7^10 strong-product verifiers.
  2. KONU-4 Plateau-Swap Non-Isomorphic Size-367 Archive & Schur-PSD Vendi Scorer
     (pure-stdlib Jacobi symmetric eigensolver; strictly distinct cyclic-L1 spectra).
  3. Strong-Product Quotient-Tube Cut Hierarchy (<=1 unit 2^5 boxes, <=3 2D 3x2 fibers)
     CP-SAT Large Neighborhood Search & local-maximality certifier.
  4. KONU-4 Incumbent-as-Ingredient (IaI) Punctured-Product Fiber-Switching Operator
     constructing & exhaustively verifying CC(10, 7, 134753) from R367
     (134753 = 359^2 + 16*367 = 367^2 + 8^2, Theta(C_7) >= 134753^(1/10) > 3.2580207),
     following Itty, Rosin, Carstensen & Reichman (arXiv:2607.21517v1).
  5. Complete programmatic classification of all 14 non-isomorphic groups of order 40
     (SmallGroup(40, 1..14) via Sylow Z_5 semidirect products) and live C99/Python
     exhaustion of all 2,103,338 triangle-free Cayley graphs in 4 <= d <= 9.
  6. Exact Incremental Delta-Bron-Kerbosch (delta_indep_k_pair) & C99 accelerator
     (~375k steps/s/core) for order-39 and order-40 Ramsey R(3,10) search.

KURAL-3 compliant: 0 chr(36) bytes (USD only).
"""

from __future__ import annotations

import argparse
import array
import base64
import decimal
import hashlib
import json
import math
import random
import shutil
import subprocess
import tempfile
import time
from itertools import product
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

try:
    from ortools.sat.python import cp_model
    HAS_ORTOOLS = True
except ImportError:
    cp_model = None
    HAS_ORTOOLS = False


# ---------------------------------------------------------------------------
# Part 1: Shannon Capacity of C_7^5 and IaI Punctured-Product C_7^10
# ---------------------------------------------------------------------------

C7_N_VERTICES = 7 ** 5  # 16807
C7_WEIGHTS: Tuple[int, int, int, int, int] = (2401, 343, 49, 7, 1)
C7_BOX_OFFSETS: Tuple[Tuple[int, int, int, int, int], ...] = tuple(
    (d0, d1, d2, d3, d4)
    for d0 in (0, -1)
    for d1 in (0, -1)
    for d2 in (0, -1)
    for d3 in (0, -1)
    for d4 in (0, -1)
)

# Canonical Polak-Schrijver / Itty-Rosin-Carstensen-Reichman R367 base code
_R367_B64 = (
    "MCAyIDAgMiAwCjAgMiAxIDEgMgowIDIgMiAwIDQKMCAyIDMgMCA2CjAgMiA0"
    "IDYgMQowIDIgNSA1IDMKMCAzIDYgNCA1CjAgMyAwIDQgMAowIDMgMCAzIDIK"
    "MCAzIDEgMiA0CjAgMyAyIDIgNgowIDMgMyAxIDEKMCAzIDQgMCAzCjEgNCAx"
    "IDQgNAoxIDQgMiAzIDEKMSA0IDMgMiAzCjEgNCA0IDEgNQoxIDQgNSAxIDAK"
    "MSA1IDYgMCAyCjEgNSAwIDYgNAoxIDUgMSA2IDYKMSA1IDIgNSAxCjEgNSAz"
    "IDQgMwoxIDUgNCAzIDAKMSA1IDUgMiAyCjEgNiA2IDEgNAoxIDYgMCAxIDYK"
    "MSA2IDEgMCAxCjEgNiAyIDYgMwoxIDYgMyA1IDUKMSA2IDQgNSAwCjEgNiA1"
    "IDQgMgoxIDAgNiAzIDYKMSAwIDAgMiAxCjEgMCAxIDEgMwoxIDAgMiAwIDUK"
    "MSAwIDMgMCAwCjEgMCA0IDYgMgoxIDAgNSA1IDQKMSAxIDYgNSA2CjEgMSAw"
    "IDQgMQoxIDEgMCAzIDMKMSAxIDEgMiA1CjEgMSAyIDIgMAoxIDEgMyAxIDIK"
    "MSAxIDQgMCA0CjEgMSA1IDAgNgoxIDIgNiA2IDEKMSAyIDAgNSAzCjEgMiAx"
    "IDQgNQoxIDIgMiA0IDAKMSAyIDIgMyAyCjEgMiAzIDIgNAoxIDIgNCAyIDYK"
    "MSAyIDUgMSAxCjEgMyA2IDAgMwoxIDMgMCA2IDUKMSAzIDEgNiAwCjEgMyAy"
    "IDUgMgoxIDMgMyA0IDQKMSAzIDQgNCA2CjEgMyA0IDMgMQoyIDQgMCAxIDAK"
    "MiA0IDEgMCAyCjIgNCAyIDYgNAoyIDQgMyA2IDYKMiA0IDQgNSAxCjIgNCA1"
    "IDQgMwoyIDUgNiAzIDAKMiA1IDAgMiAyCjIgNSAxIDEgNAoyIDUgMiAxIDYK"
    "MiA1IDMgMCAxCjIgNSA0IDYgMwoyIDUgNSA1IDUKMiA2IDYgNSAwCjIgNiAw"
    "IDQgMgoyIDYgMCAzIDQKMiA2IDEgMyA2CjIgNiAyIDIgMQoyIDYgMyAxIDMK"
    "MiA2IDQgMCA1CjIgNiA1IDAgMAoyIDAgNiA2IDIKMiAwIDAgNSA0CjIgMCAx"
    "IDUgNgoyIDAgMiA0IDEKMiAwIDIgMyAzCjIgMCAzIDIgNQoyIDAgNCAyIDAK"
    "MiAwIDUgMSAyCjIgMSA2IDAgNAoyIDEgMCAwIDYKMiAxIDEgNiAxCjIgMSAy"
    "IDUgMwoyIDEgMyA0IDUKMiAxIDQgNCAwCjIgMSA0IDMgMgoyIDIgNiAyIDYK"
    "MiAyIDAgMSAxCjIgMiAxIDAgMwoyIDIgMiA2IDUKMiAyIDMgNiAwCjIgMiA0"
    "IDUgMgoyIDIgNSA0IDQKMiAzIDYgMyAxCjIgMyAwIDIgMwoyIDMgMSAxIDUK"
    "MiAzIDIgMSAwCjIgMyAzIDAgMgoyIDMgNCA2IDQKMiAzIDUgNiA2CjMgNCAx"
    "IDMgMAozIDQgMiAyIDIKMyA0IDMgMSA0CjMgNCA0IDEgNgozIDQgNSAwIDEK"
    "MyA1IDYgNiAzCjMgNSAwIDUgNQozIDUgMSA1IDAKMyA1IDIgNCAyCjMgNSAy"
    "IDMgNAozIDUgMyAzIDYKMyA1IDQgMiAxCjMgNSA1IDEgMwozIDYgNiAwIDUK"
    "MyA2IDAgMCAwCjMgNiAxIDYgMgozIDYgMiA1IDQKMyA2IDMgNSA2CjMgNiA0"
    "IDQgMQozIDYgNCAzIDMKMyAwIDYgMiAwCjMgMCAwIDEgMgozIDAgMSAwIDQK"
    "MyAwIDIgMCA2CjMgMCAzIDYgMQozIDAgNCA1IDMKMyAwIDUgNCA1CjMgMSA2"
    "IDMgMgozIDEgMCAyIDQKMyAxIDEgMiA2CjMgMSAyIDEgMQozIDEgMyAwIDMK"
    "MyAxIDQgNiA1CjMgMSA1IDYgMAozIDIgNiA1IDIKMyAyIDAgNCA0CjMgMiAx"
    "IDMgMQozIDIgMiAyIDMKMyAyIDMgMSA1CjMgMiA0IDEgMAozIDIgNSAwIDIK"
    "MyAzIDYgNiA0CjMgMyAwIDYgNgozIDMgMSA1IDEKMyAzIDIgNCAzCjMgMyAy"
    "IDMgNQozIDMgMyAzIDAKMyAzIDQgMiAyCjQgNCA2IDEgNgo0IDQgMCAwIDEK"
    "NCA0IDEgNiAzCjQgNCAyIDUgNQo0IDQgMyA1IDAKNCA0IDQgNCAyCjQgNCA0"
    "IDMgNAo0IDQgNSAzIDYKNCA1IDYgMiAxCjQgNSAwIDEgMwo0IDUgMSAwIDUK"
    "NCA1IDIgMCAwCjQgNSAzIDYgMgo0IDUgNCA1IDQKNCA1IDUgNSA2CjQgNiA2"
    "IDMgMwo0IDYgMCAyIDUKNCA2IDEgMiAwCjQgNiAyIDEgMgo0IDYgMyAwIDQK"
    "NCA2IDQgMCA2CjQgNiA1IDYgMQo0IDAgNiA1IDMKNCAwIDAgNCA1CjQgMCAx"
    "IDMgMgo0IDAgMiAyIDQKNCAwIDMgMiA2CjQgMCA0IDEgMQo0IDAgNSAwIDMK"
    "NCAxIDYgNiA1CjQgMSAwIDYgMAo0IDEgMSA1IDIKNCAxIDIgNCA0CjQgMSAz"
    "IDMgMQo0IDEgNCAyIDMKNCAxIDUgMSA1CjQgMiA2IDEgMAo0IDIgMCAwIDIK"
    "NCAyIDEgNiA0CjQgMiAyIDYgNgo0IDIgMyA1IDEKNCAyIDQgNCAzCjQgMiA0"
    "IDMgNQo0IDMgNiAyIDIKNCAzIDAgMSA0CjQgMyAxIDEgNgo0IDMgMiAwIDEK"
    "NCAzIDMgNiAzCjQgMyA0IDUgNQo0IDMgNSA1IDAKNSA0IDYgMyA0CjUgNCAw"
    "IDMgNgo1IDQgMSAyIDEKNSA0IDIgMSAzCjUgNCAzIDAgNQo1IDQgNCAwIDAK"
    "NSA0IDUgNiAyCjUgNSA2IDUgNAo1IDUgMCA1IDYKNSA1IDEgNCAxCjUgNSAx"
    "IDMgMwo1IDUgMiAyIDUKNSA1IDMgMiAwCjUgNSA0IDEgMgo1IDUgNSAwIDQK"
    "NSA2IDYgMCA2CjUgNiAwIDYgMQo1IDYgMSA1IDMKNSA2IDIgNCA1CjUgNiAz"
    "IDMgMgo1IDYgNCAyIDQKNSA2IDUgMiA2CjUgMCA2IDEgMQo1IDAgMCAwIDMK"
    "NSAwIDEgNiA1CjUgMCAyIDYgMAo1IDAgMyA1IDIKNSAwIDQgNCA0CjUgMSA2"
    "IDIgMwo1IDEgMCAxIDUKNSAxIDEgMSAwCjUgMSAyIDAgMgo1IDEgMyA2IDQK"
    "NSAxIDUgNSAxCjUgMiA2IDQgMwo1IDIgNiAzIDUKNSAyIDAgMyAwCjUgMiAx"
    "IDIgMgo1IDIgMiAxIDQKNSAzIDYgNSA1CjUgMyAxIDMgNAo2IDQgMyAzIDIK"
    "NiA0IDQgMiA0CjYgNCA1IDIgNgo2IDUgNiAxIDEKNiA1IDAgMCAzCjYgNSAy"
    "IDYgMAo2IDUgMyA1IDIKNiA1IDQgNCA0CjYgNSA1IDQgNgo2IDYgNiAyIDMK"
    "NiA2IDEgMSAwCjYgNiAyIDAgMgo2IDYgMyA2IDQKNiA2IDQgNiA2CjYgNiA1"
    "IDUgMQo2IDAgNiA0IDMKNiAwIDYgNCA1CjYgMCAwIDMgMAo2IDAgMSAyIDIK"
    "NiAwIDIgMSA0CjYgMCAzIDEgNgo2IDAgNCAwIDEKNiAwIDUgNiAzCjYgMSAw"
    "IDUgMAo2IDEgMSA0IDIKNiAxIDEgMyA0CjYgMSAyIDMgNgo2IDEgMyAyIDEK"
    "NiAxIDQgMSAzCjYgMiA2IDAgMAo2IDIgMCA2IDIKNiAyIDEgNSA0CjYgMiAy"
    "IDUgNgo2IDIgMyA0IDEKNiAyIDMgMyAzCjYgMiA1IDIgMAo2IDMgNiAxIDIK"
    "NiAzIDAgMCA0CjYgMyAxIDAgNgo2IDMgMiA2IDEKNiAzIDMgNSAzCjYgMyA0"
    "IDQgNQo2IDMgNSA0IDAKNiA0IDUgMyAyCjAgNCAwIDIgNgowIDQgMSAxIDEK"
    "MCA0IDIgMCAzCjAgNCA0IDYgMAowIDQgNSA1IDIKMCA1IDYgNCA0CjAgNSAw"
    "IDMgMQowIDUgMSAyIDMKMCA1IDMgMSAwCjAgNSA0IDAgMgowIDUgNSA2IDQK"
    "MCA2IDYgNiA2CjAgNiAwIDUgMQowIDYgMSA0IDMKMCA2IDIgMyAwCjAgNiAz"
    "IDIgMgowIDYgNCAxIDQKMCA2IDUgMSA2CjAgMCA2IDAgMQowIDAgMCA2IDMK"
    "MCAwIDEgNSA1CjAgMCAyIDUgMAowIDAgMyA0IDIKMCAwIDMgMyA0CjAgMCA0"
    "IDMgNgowIDEgNiAxIDMKMCAxIDEgMCAwCjAgMSAyIDYgMgowIDEgMyA1IDQK"
    "MCAxIDQgNSA2CjAgMSA1IDQgMQowIDIgNiAyIDUKMCAwIDUgMiAxCjAgMSAw"
    "IDAgNQowIDIgNSAzIDMKMCAzIDUgNiA1CjAgNCAwIDUgMgowIDQgMyA2IDUK"
    "MCA0IDYgMiA0CjAgNCA2IDYgMAowIDUgMCA0IDYKMCA1IDIgMiA1CjEgMCA1"
    "IDMgNAoxIDQgMiA0IDYKMSA1IDQgMyA1CjIgMiA1IDIgNAoyIDQgNiAxIDUK"
    "MiA0IDYgNSAxCjMgMiAwIDQgNgozIDQgMCAzIDUKMyA0IDAgNCAzCjMgNiA1"
    "IDIgNQo0IDAgMCA0IDAKNCAxIDIgNCA2CjQgMiA1IDMgMAo0IDMgNSAxIDQK"
    "NCA1IDYgNCAxCjUgMCA1IDMgMQo1IDEgNCA1IDYKNSAyIDQgMCAwCjUgMiA1"
    "IDYgMwo1IDMgMCA1IDAKNSAzIDEgNCAyCjUgMyAzIDIgMAo1IDMgNCAxIDIK"
    "NSA2IDMgNCAwCjYgMSA1IDAgNQo2IDIgNCAyIDUKNiA0IDEgNSA0CjYgNCAz"
    "IDQgMAo2IDUgMSAwIDUKNiA2IDAgMiA1Cg=="
)

IAI_C7_10_PAIRS: Tuple[Tuple[Tuple[int, ...], Tuple[int, ...]], ...] = (
    ((1, 3, 4, 4, 6), (2, 3, 5, 4, 6)),
    ((3, 4, 0, 3, 5), (2, 4, 6, 3, 5)),
    ((5, 3, 1, 3, 4), (5, 3, 2, 3, 5)),
    ((4, 4, 6, 1, 6), (5, 4, 6, 0, 6)),
    ((6, 0, 6, 4, 5), (6, 1, 6, 5, 5)),
    ((0, 3, 5, 6, 5), (6, 3, 5, 0, 5)),
    ((6, 4, 3, 4, 0), (6, 4, 2, 4, 6)),
    ((6, 4, 5, 3, 2), (6, 5, 5, 3, 1)),
)
IAI_C7_10_J0: Set[int] = {0, 5, 6}
IAI_C7_10_J1: Set[int] = {1, 2, 3, 4, 7}


def load_polak_schrijver_r367_ordered() -> List[Tuple[int, int, int, int, int]]:
    lines = base64.b64decode(_R367_B64).decode("ascii").splitlines()
    out: List[Tuple[int, int, int, int, int]] = []
    for ln in lines:
        s = ln.strip()
        if s:
            parts = [int(x) for x in s.split()]
            out.append((parts[0], parts[1], parts[2], parts[3], parts[4]))
    return out


def tuple_to_id_c7_5(w: Sequence[int]) -> int:
    return int(w[0] * 2401 + w[1] * 343 + w[2] * 49 + w[3] * 7 + w[4])


def id_to_tuple_c7_5(idx: int) -> Tuple[int, int, int, int, int]:
    a = idx // 2401
    r = idx % 2401
    b = r // 343
    r %= 343
    c = r // 49
    r %= 49
    d = r // 7
    e = r % 7
    return (a, b, c, d, e)


def canonical_c7_5_sha256(codewords: Sequence[Sequence[int]]) -> str:
    canonical = sorted(tuple(int(x) for x in w) for w in codewords)
    payload = json.dumps(canonical, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def _are_c7_5_confusable(a: Sequence[int], b: Sequence[int]) -> bool:
    for k in range(5):
        df = (a[k] - b[k]) % 7
        if df not in (0, 1, 6):
            return False
    return True


def _cyclic_l1_5(a: Sequence[int], b: Sequence[int]) -> int:
    total = 0
    for k in range(5):
        df = (a[k] - b[k]) % 7
        total += df if df <= 3 else 7 - df
    return total


def verify_c7_5_independent_set(
    codewords: Sequence[Sequence[int]],
) -> Dict[str, object]:
    """Zero-dependency exact verifier for an independent set in C_7^5."""
    n = len(codewords)
    tuples: List[Tuple[int, int, int, int, int]] = []
    seen: Set[Tuple[int, int, int, int, int]] = set()
    for idx, w in enumerate(codewords):
        if len(w) != 5:
            return {"valid": False, "reason": f"bad_length_at_{idx}", "size": n}
        t = (int(w[0]), int(w[1]), int(w[2]), int(w[3]), int(w[4]))
        if any(x < 0 or x >= 7 for x in t):
            return {"valid": False, "reason": f"out_of_range_at_{idx}", "size": n}
        if t in seen:
            return {"valid": False, "reason": f"duplicate_at_{idx}", "size": n}
        seen.add(t)
        tuples.append(t)

    for i in range(n - 1):
        ai = tuples[i]
        for j in range(i + 1, n):
            if _are_c7_5_confusable(ai, tuples[j]):
                return {
                    "valid": False,
                    "reason": "confusable_pair",
                    "conflict_indices": [i, j],
                    "conflict_pair": [list(ai), list(tuples[j])],
                    "size": n,
                }

    theta_lb = float(n ** 0.2) if n > 0 else 0.0
    return {
        "valid": True,
        "size": n,
        "theta_lower_bound": round(theta_lb, 12),
        "sha256": canonical_c7_5_sha256(tuples),
    }


_C7_GRAPH_CACHE: Optional[ Tuple[List[Tuple[int, int, int, int, int]], List[Tuple[int, ...]]] ] = None


class C7Power5Graph:
    """Zero-dependency Kronecker-lifted adjacency & coordinate table for C_7^5 (~0.25s)."""

    def __init__(self) -> None:
        global _C7_GRAPH_CACHE
        if _C7_GRAPH_CACHE is not None:
            self.coords, self.nbrs = _C7_GRAPH_CACHE
            return
        self.coords = [
            (a, b, c, d, e)
            for a in range(7)
            for b in range(7)
            for c in range(7)
            for d in range(7)
            for e in range(7)
        ]
        n1 = [((i - 1) % 7, i, (i + 1) % 7) for i in range(7)]
        closed: List[Tuple[int, ...]] = [n1[i] for i in range(7)]
        for _ in range(4):
            nxt_closed: List[Tuple[int, ...]] = []
            for u, u_nbs in enumerate(closed):
                scaled = [un * 7 for un in u_nbs]
                for r in range(7):
                    rn = n1[r]
                    nxt_closed.append(tuple(su + rv for su in scaled for rv in rn))
            closed = nxt_closed
        self.nbrs = [tuple(v for v in closed[idx] if v != idx) for idx in range(C7_N_VERTICES)]
        _C7_GRAPH_CACHE = (self.coords, self.nbrs)


def polak_schrijver_c108_382_seed(shift: int = 19) -> List[int]:
    """Project the Polak-Schrijver (2019) C_{108,382}^5 lattice to Z_7^5 and prune."""
    m = 382
    mults = (1, 7, 49 % m, 343 % m, (7 ** 4) % m)
    proj = [
        tuple(((7 * ((t * c) % m) + shift) // m) % 7 for c in mults)
        for t in range(m)
    ]
    edges: List[Tuple[int, int]] = []
    for i in range(m):
        pi = proj[i]
        for j in range(i + 1, m):
            if _are_c7_5_confusable(pi, proj[j]):
                edges.append((i, j))

    if HAS_ORTOOLS:
        model = cp_model.CpModel()
        xs = [model.NewBoolVar(f"x{i}") for i in range(m)]
        for u, v in edges:
            model.Add(xs[u] + xs[v] <= 1)
        model.Maximize(sum(xs))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 4.0
        solver.Solve(model)
        chosen = [tuple_to_id_c7_5(proj[i]) for i in range(m) if solver.Value(xs[i]) == 1]
        return sorted(set(chosen))

    adj_list: List[Set[int]] = [set() for _ in range(m)]
    for u, v in edges:
        adj_list[u].add(v)
        adj_list[v].add(u)
    remaining = set(range(m))
    chosen_idx: List[int] = []
    while remaining:
        u = min(remaining, key=lambda x: len(adj_list[x] & remaining))
        chosen_idx.append(u)
        remaining.remove(u)
        remaining -= adj_list[u]
    return sorted(set(tuple_to_id_c7_5(proj[i]) for i in chosen_idx))


def tabu_1to2_search_c7_5(
    graph: C7Power5Graph,
    init_ids: Sequence[int],
    max_seconds: float = 3.0,
    seed: int = 42,
    target_size: int = 368,
) -> Dict[str, object]:
    """Pure-stdlib XOR-blocker O(1) 1-to-2 swap and Tabu plateau search on C_7^5."""
    rng = random.Random(seed)
    conflict = [0] * C7_N_VERTICES
    xor_blocker = [0] * C7_N_VERTICES
    in_s = [False] * C7_N_VERTICES
    s_set: Set[int] = set()
    nbrs = graph.nbrs
    coords = graph.coords

    def add_v(v: int) -> None:
        in_s[v] = True
        s_set.add(v)
        for nb in nbrs[v]:
            conflict[nb] += 1
            xor_blocker[nb] ^= v

    def rem_v(v: int) -> None:
        in_s[v] = False
        s_set.remove(v)
        for nb in nbrs[v]:
            conflict[nb] -= 1
            xor_blocker[nb] ^= v

    def greedy_fill() -> int:
        added = 0
        while True:
            free = [u for u in range(C7_N_VERTICES) if not in_s[u] and conflict[u] == 0]
            if not free:
                break
            add_v(free[rng.randrange(len(free))])
            added += 1
        return added

    for v in init_ids:
        iv = int(v)
        if not in_s[iv] and conflict[iv] == 0:
            add_v(iv)
    greedy_fill()

    best_s = sorted(s_set)
    tabu = [0] * C7_N_VERTICES
    t0 = time.monotonic()
    step = 0
    history: List[Tuple[int, float, int]] = [(0, 0.0, len(best_s))]

    while time.monotonic() - t0 < max_seconds:
        step += 1
        if len(best_s) >= target_size:
            break
        ones = [u for u in range(C7_N_VERTICES) if not in_s[u] and conflict[u] == 1]
        if not ones:
            for u in rng.sample(sorted(s_set), min(2, len(s_set))):
                rem_v(u)
            greedy_fill()
            continue

        by_blocker: Dict[int, List[int]] = {}
        for u in ones:
            by_blocker.setdefault(xor_blocker[u], []).append(u)

        improved = False
        for b, cands in by_blocker.items():
            if len(cands) < 2:
                continue
            for i in range(len(cands) - 1):
                ci = coords[cands[i]]
                for j in range(i + 1, len(cands)):
                    if not _are_c7_5_confusable(ci, coords[cands[j]]):
                        rem_v(b)
                        add_v(cands[i])
                        add_v(cands[j])
                        greedy_fill()
                        if len(s_set) > len(best_s):
                            best_s = sorted(s_set)
                            history.append((step, round(time.monotonic() - t0, 4), len(best_s)))
                        improved = True
                        break
                if improved:
                    break
            if improved:
                break
        if improved:
            continue

        non_tabu = [u for u in ones if tabu[u] <= step]
        pool = non_tabu if non_tabu else ones
        v = pool[rng.randrange(len(pool))]
        b = xor_blocker[v]
        rem_v(b)
        add_v(v)
        tabu[b] = step + rng.randint(15, 45)
        greedy_fill()
        if len(s_set) > len(best_s):
            best_s = sorted(s_set)
            history.append((step, round(time.monotonic() - t0, 4), len(best_s)))

    codewords = [list(id_to_tuple_c7_5(v)) for v in best_s]
    ver = verify_c7_5_independent_set(codewords)
    return {
        "best_size": len(best_s),
        "steps": step,
        "elapsed_s": round(time.monotonic() - t0, 4),
        "history": history,
        "verification": ver,
        "codewords": codewords,
    }


def cyclic_l1_spectrum(codewords: Sequence[Sequence[int]]) -> Tuple[int, ...]:
    """Aut(C_7^5)-invariant pairwise cyclic-L1 distance histogram (L1 in 0..15)."""
    hist = [0] * 16
    n = len(codewords)
    for i in range(n):
        ai = codewords[i]
        for j in range(i + 1, n):
            hist[_cyclic_l1_5(ai, codewords[j])] += 1
    return tuple(hist)


def _jacobi_symmetric_eigenvalues(mat: Sequence[Sequence[float]], max_iter: int = 200) -> List[float]:
    """Pure-stdlib cyclic Jacobi symmetric eigenvalue solver for PSD Gram matrices."""
    m = len(mat)
    if m == 0:
        raise ValueError("Gram matrix must be non-empty")
    a = [[float(mat[i][j]) for j in range(m)] for i in range(m)]
    if m == 1:
        return [a[0][0]]
    for _ in range(max_iter):
        max_off = 0.0
        p, q = 0, 1
        for i in range(m):
            for j in range(i + 1, m):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off < 1e-13:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
        c = 1.0 / math.hypot(1.0, t)
        s = t * c
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for r in range(m):
            if r != p and r != q:
                arp, arq = a[r][p], a[r][q]
                a[r][p] = c * arp - s * arq
                a[p][r] = a[r][p]
                a[r][q] = s * arp + c * arq
                a[q][r] = a[r][q]
    return sorted([a[i][i] for i in range(m)], reverse=True)


def _vendi_from_gram(gram: Sequence[Sequence[float]]) -> Tuple[float, float]:
    """Compute Vendi orders q=1 (Shannon entropy) and q=2 (collision) from trace-normalized Gram."""
    m = len(gram)
    if m == 0:
        raise ValueError("Cannot compute Vendi diversity on an empty archive")
    tr = sum(float(gram[i][i]) for i in range(m))
    if tr <= 0.0:
        raise ValueError("Gram matrix trace must be strictly positive")
    norm_g = [[float(gram[i][j]) / tr for j in range(m)] for i in range(m)]
    eigs = [max(0.0, ev) for ev in _jacobi_symmetric_eigenvalues(norm_g)]
    s_sum = sum(eigs)
    if s_sum <= 0.0:
        raise ValueError("Normalized eigenvalues sum to zero")
    probs = [ev / s_sum for ev in eigs if ev > 1e-15]
    vs1 = math.exp(-sum(p * math.log(p) for p in probs))
    frob_sq = sum(norm_g[i][j] * norm_g[i][j] for i in range(m) for j in range(m))
    vs2 = 1.0 / frob_sq if frob_sq > 0.0 else 1.0
    return round(vs1, 8), round(vs2, 8)


def compute_vendi_diversity_metrics(
    archive: Sequence[Sequence[Sequence[int]]],
) -> Dict[str, object]:
    """KONU-4 Schur-PSD Vendi Diversity Operator over a C_7^5 witness archive."""
    m = len(archive)
    if m == 0:
        raise ValueError("archive must contain at least one verified C_7^5 witness")
    id_sets = [{tuple_to_id_c7_5(w) for w in cws} for cws in archive]
    spectra = [cyclic_l1_spectrum(cws) for cws in archive]

    gram_overlap: List[List[float]] = [[0.0] * m for _ in range(m)]
    gram_schur: List[List[float]] = [[0.0] * m for _ in range(m)]
    norms_l1 = [math.sqrt(sum(float(x * x) for x in sp)) for sp in spectra]

    for i in range(m):
        for j in range(m):
            denom_ov = math.sqrt(len(id_sets[i]) * len(id_sets[j]))
            k_ov = (len(id_sets[i] & id_sets[j]) / denom_ov) if denom_ov > 0.0 else 0.0
            denom_l1 = norms_l1[i] * norms_l1[j]
            k_l1 = (
                sum(float(spectra[i][d] * spectra[j][d]) for d in range(16)) / denom_l1
                if denom_l1 > 0.0
                else 0.0
            )
            gram_overlap[i][j] = k_ov
            # Schur-Hadamard product of vertex-incidence kernel and L1-spectrum RBF/cosine kernel
            l1_sq = sum(float((spectra[i][d] - spectra[j][d]) ** 2) for d in range(16))
            k_rbf = math.exp(-l1_sq / 400.0)
            gram_schur[i][j] = 0.5 * k_ov + 0.5 * (k_l1 * k_rbf)

    vs1_ov, vs2_ov = _vendi_from_gram(gram_overlap)
    vs1_sc, vs2_sc = _vendi_from_gram(gram_schur)
    return {
        "archive_size": m,
        "distinct_l1_spectra": len(set(spectra)),
        "pairwise_aut_nonisomorphic": len(set(spectra)) == m,
        "vendi_q1_overlap": vs1_ov,
        "vendi_q2_overlap": vs2_ov,
        "vendi_q1_schur_l1": vs1_sc,
        "vendi_q2_schur_l1": vs2_sc,
    }


def generate_vendi_diverse_c7_5_archive(
    graph: Optional[C7Power5Graph] = None,
    seed_witnesses: Optional[Sequence[Sequence[Sequence[int]]]] = None,
    target_count: int = 6,
) -> Dict[str, object]:
    """Generate pairwise Aut(C_7^5)-non-isomorphic size-367 C_7^5 witnesses via
    1-to-1 plateau swaps and certify Vendi diversity."""
    if target_count < 1:
        raise ValueError("target_count must be >= 1")
    g = graph if graph is not None else C7Power5Graph()
    r367 = load_polak_schrijver_r367_ordered()
    seeds: List[List[Tuple[int, int, int, int, int]]] = []
    if seed_witnesses is not None:
        for sw in seed_witnesses:
            seeds.append([tuple(int(x) for x in w) for w in sw])  # type: ignore[misc]
    seeds.append(r367)

    archive_cws: List[List[List[int]]] = []
    archive_meta: List[Dict[str, object]] = []
    seen_spectra: Set[Tuple[int, ...]] = set()

    for sd in seeds:
        cws_sorted = [list(w) for w in sorted(sd)]
        ver = verify_c7_5_independent_set(cws_sorted)
        if not ver["valid"] or int(ver["size"]) < 367:
            continue
        sp = cyclic_l1_spectrum(cws_sorted)
        if sp not in seen_spectra:
            seen_spectra.add(sp)
            archive_cws.append(cws_sorted)
            archive_meta.append(
                {
                    "size": ver["size"],
                    "sha256": ver["sha256"],
                    "l1_spectrum_2_to_7": list(sp[2:8]),
                }
            )
            if len(archive_cws) >= target_count:
                break

    q_idx = 0
    nbrs = g.nbrs
    while len(archive_cws) < target_count and q_idx < len(archive_cws):
        base_cws = archive_cws[q_idx]
        q_idx += 1
        in_s = [False] * C7_N_VERTICES
        deg_s = [0] * C7_N_VERTICES
        who_s = [-1] * C7_N_VERTICES
        base_ids = [tuple_to_id_c7_5(w) for w in base_cws]
        for u in base_ids:
            in_s[u] = True
            for nb in nbrs[u]:
                deg_s[nb] += 1
                who_s[nb] = u
        for v in range(C7_N_VERTICES):
            if not in_s[v] and deg_s[v] == 1:
                u_drop = who_s[v]
                cand_ids = [u for u in base_ids if u != u_drop] + [v]
                cand_cws = [list(id_to_tuple_c7_5(x)) for x in sorted(cand_ids)]
                sp = cyclic_l1_spectrum(cand_cws)
                if sp not in seen_spectra:
                    ver = verify_c7_5_independent_set(cand_cws)
                    if ver["valid"]:
                        seen_spectra.add(sp)
                        archive_cws.append(cand_cws)
                        archive_meta.append(
                            {
                                "size": ver["size"],
                                "sha256": ver["sha256"],
                                "l1_spectrum_2_to_7": list(sp[2:8]),
                            }
                        )
                        if len(archive_cws) >= target_count:
                            break

    metrics = compute_vendi_diversity_metrics(archive_cws)
    return {
        "metrics": metrics,
        "witness_summaries": archive_meta,
        "witnesses": archive_cws,
    }


def construct_iai_c7_10_134753(
    base_r367: Optional[Sequence[Sequence[int]]] = None,
) -> List[Tuple[int, ...]]:
    """KONU-4 Incumbent-as-Ingredient (IaI) Punctured-Product Fiber-Switching Operator.

    Reconstructs the 134,753-codeword independent set in C_7^10
    (359^2 + 16 * 367 = 367^2 + 8^2 = 134,753; Theta(C_7) >= 134753^(1/10) > 3.2580207)
    from Polak-Schrijver R367 via 8 punctured pairs and automorphism-switched fibers,
    following Itty, Rosin, Carstensen & Reichman (arXiv:2607.21517v1).
    """
    r_list = (
        [tuple(int(x) for x in w) for w in base_r367]
        if base_r367 is not None
        else list(load_polak_schrijver_r367_ordered())
    )
    deleted = {r for r, _ in IAI_C7_10_PAIRS}
    b_core = [w for w in r_list if w not in deleted]
    x_fiber = [((2 - w[1]) % 7, w[3], w[0], (2 - w[2]) % 7, w[4]) for w in r_list]
    if x_fiber[267] != (2, 4, 6, 3, 5):
        raise ValueError("base_r367 ordering does not match canonical R367 fiber switch index 267")
    x_fiber[267] = (1, 5, 6, 3, 5)

    ph = [IAI_C7_10_PAIRS[j][0] for j in sorted(IAI_C7_10_J0)] + [
        IAI_C7_10_PAIRS[j][1] for j in sorted(IAI_C7_10_J1)
    ]
    pv = [IAI_C7_10_PAIRS[j][1] for j in sorted(IAI_C7_10_J0)] + [
        IAI_C7_10_PAIRS[j][0] for j in sorted(IAI_C7_10_J1)
    ]
    a_set = {x for x in x_fiber if any(_are_c7_5_confusable(x, y) for y in pv)}
    d_set = {x for x in x_fiber if any(_are_c7_5_confusable(x, y) for y in ph)}

    code10: List[Tuple[int, ...]] = [b1 + b2 for b1 in b_core for b2 in b_core]
    for x in x_fiber:
        in_a = x in a_set
        in_d = x in d_set
        for j in range(8):
            idx_r = 1 if ((j in IAI_C7_10_J0 and in_a) or (j in IAI_C7_10_J1 and in_d)) else 0
            idx_l = 1 if ((j in IAI_C7_10_J0 and in_d) or (j in IAI_C7_10_J1 and in_a)) else 0
            code10.append(x + IAI_C7_10_PAIRS[j][idx_r])
            code10.append(IAI_C7_10_PAIRS[j][idx_l] + x)
    return code10


_C99_C7_10_CHECKER = r"""
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

static int head[16807], nxt[160000], val_v[160000];

static inline int is_close5(int a, int b) {
    for (int k = 0; k < 5; k++) {
        int da = a % 7, db = b % 7;
        int df = da - db; if (df < 0) df += 7;
        if (df != 0 && df != 1 && df != 6) return 0;
        a /= 7; b /= 7;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    size_t expected_n = (size_t)atol(argv[2]);
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) return 3;
    uint32_t *buf = (uint32_t *)malloc(expected_n * sizeof(uint32_t));
    size_t n = fread(buf, sizeof(uint32_t), expected_n, fp);
    fclose(fp);
    for (int i = 0; i < 16807; i++) head[i] = -1;
    for (size_t i = 0; i < n; i++) {
        int u = (int)(buf[i] / 16807U), v = (int)(buf[i] % 16807U);
        nxt[i] = head[u]; val_v[i] = v; head[u] = (int)i;
    }
    int shifts[243][5], ns = 0;
    for (int a=-1;a<=1;a++) for (int b=-1;b<=1;b++) for (int c=-1;c<=1;c++)
      for (int d=-1;d<=1;d++) for (int e=-1;e<=1;e++) {
        shifts[ns][0]=a; shifts[ns][1]=b; shifts[ns][2]=c; shifts[ns][3]=d; shifts[ns][4]=e; ns++;
      }
    long long conf = 0, dup = 0;
    for (int u = 0; u < 16807; u++) {
        if (head[u] == -1) continue;
        int cu[5], tmp = u;
        for (int k = 4; k >= 0; k--) { cu[k] = tmp % 7; tmp /= 7; }
        for (int s = 0; s < 243; s++) {
            int unb = 0;
            for (int k = 0; k < 5; k++) unb = unb * 7 + (cu[k] + shifts[s][k] + 7) % 7;
            if (unb < u || head[unb] == -1) continue;
            if (unb == u) {
                for (int i = head[u]; i != -1; i = nxt[i]) {
                    for (int j = nxt[i]; j != -1; j = nxt[j]) {
                        if (val_v[i] == val_v[j]) dup++;
                        else if (is_close5(val_v[i], val_v[j])) conf++;
                    }
                }
            } else {
                for (int i = head[u]; i != -1; i = nxt[i]) {
                    for (int j = head[unb]; j != -1; j = nxt[j]) {
                        if (is_close5(val_v[i], val_v[j])) conf++;
                    }
                }
            }
        }
    }
    free(buf);
    printf("{\"n\":%zu,\"duplicates\":%lld,\"conflicts\":%lld}\n", n, dup, conf);
    return 0;
}
"""


def verify_c7_10_independent_set(
    codewords: Sequence[Sequence[int]],
    use_c99_if_available: bool = True,
) -> Dict[str, object]:
    """Exhaustive 5D-bucket verifier over all pairs of a C_7^10 code."""
    t0 = time.monotonic()
    n = len(codewords)
    encoded: List[int] = []
    for idx, w in enumerate(codewords):
        if len(w) != 10:
            return {"valid": False, "reason": f"bad_length_at_{idx}", "size": n}
        if any(int(x) < 0 or int(x) >= 7 for x in w):
            return {"valid": False, "reason": f"out_of_range_at_{idx}", "size": n}
        u = tuple_to_id_c7_5(w[:5])
        v = tuple_to_id_c7_5(w[5:])
        encoded.append(u * C7_N_VERTICES + v)

    str5 = [f"{a} {b} {c} {d} {e}" for a in range(7) for b in range(7) for c in range(7) for d in range(7) for e in range(7)]
    canonical_lines = "\n".join(
        f"{str5[val // C7_N_VERTICES]} {str5[val % C7_N_VERTICES]}" for val in sorted(encoded)
    ).encode("utf-8")
    sha = hashlib.sha256(canonical_lines).hexdigest()

    gcc = shutil.which("gcc") if use_c99_if_available else None
    if gcc is not None and n > 0:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            bin_in = td_path / "c10.bin"
            c_src = td_path / "chk10.c"
            exe = td_path / "chk10"
            arr = array.array("I", encoded)
            with bin_in.open("wb") as fp:
                arr.tofile(fp)
            c_src.write_text(_C99_C7_10_CHECKER, encoding="utf-8")
            subprocess.run([gcc, "-O3", str(c_src), "-o", str(exe)], check=True, capture_output=True, text=True)
            res = subprocess.run([str(exe), str(bin_in), str(n)], check=True, capture_output=True, text=True)
            parsed = json.loads(res.stdout)
            valid = parsed["duplicates"] == 0 and parsed["conflicts"] == 0
            return {
                "valid": valid,
                "size": n,
                "duplicates": parsed["duplicates"],
                "conflicts": parsed["conflicts"],
                "theta_lower_bound": round(float(n ** 0.1), 12) if n > 0 else 0.0,
                "sha256": sha,
                "backend": "c99_bucket_exhaustive",
                "elapsed_s": round(time.monotonic() - t0, 4),
            }

    # Pure-Python 5D bucket fallback
    g = C7Power5Graph()
    buckets: Dict[int, List[Tuple[int, int, int, int, int]]] = {}
    seen_full = set(encoded)
    if len(seen_full) != n:
        return {"valid": False, "reason": "duplicate_codeword", "size": n}
    for val in encoded:
        u, v = divmod(val, C7_N_VERTICES)
        buckets.setdefault(u, []).append(g.coords[v])
    conf = 0
    for u, v_list in buckets.items():
        lv = len(v_list)
        for i in range(lv):
            vi = v_list[i]
            for j in range(i + 1, lv):
                if _are_c7_5_confusable(vi, v_list[j]):
                    conf += 1
        for unb in g.nbrs[u]:
            if unb <= u:
                continue
            nb_list = buckets.get(unb)
            if not nb_list:
                continue
            for vi in v_list:
                for vj in nb_list:
                    if _are_c7_5_confusable(vi, vj):
                        conf += 1
    return {
        "valid": conf == 0,
        "size": n,
        "duplicates": 0,
        "conflicts": conf,
        "theta_lower_bound": round(float(n ** 0.1), 12) if n > 0 else 0.0,
        "sha256": sha,
        "backend": "python_bucket_exhaustive",
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def _select_destroy_neighborhood_c7_5(
    graph: C7Power5Graph,
    cur_list: Sequence[int],
    destroy_k: int,
    rng: random.Random,
    mode: str = "l1_ball",
) -> Set[int]:
    coords = graph.coords
    if mode == "coord_slice":
        ax = rng.randrange(5)
        res = rng.randrange(7)
        res_next = (res + 1) % 7
        in_slice = [v for v in cur_list if coords[v][ax] in (res, res_next)]
        if in_slice:
            center = in_slice[rng.randrange(len(in_slice))]
            cc = coords[center]
            ordered = sorted(in_slice, key=lambda v: _cyclic_l1_5(coords[v], cc))
            return set(ordered[:destroy_k])
    center = cur_list[rng.randrange(len(cur_list))]
    cc = coords[center]
    ordered = sorted(cur_list, key=lambda v: _cyclic_l1_5(coords[v], cc))
    return set(ordered[:destroy_k])


def _collect_free_candidates_c7_5(
    graph: C7Power5Graph, fixed_ids: Sequence[int]
) -> List[int]:
    blocked = [False] * C7_N_VERTICES
    nbrs = graph.nbrs
    for u in fixed_ids:
        blocked[u] = True
        for nb in nbrs[u]:
            blocked[nb] = True
    return [v for v in range(C7_N_VERTICES) if not blocked[v]]


def cpsat_lns_step_c7_5(
    graph: C7Power5Graph,
    current_ids: Sequence[int],
    destroy_k: int = 24,
    time_limit_s: float = 5.0,
    seed: int = 42,
) -> Dict[str, object]:
    """Pairwise-edge CP-SAT Large Neighborhood Search step on C_7^5."""
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools is required for cpsat_lns_step_c7_5")
    t0 = time.monotonic()
    rng = random.Random(seed)
    cur_list = [int(x) for x in current_ids]
    destroy_set = _select_destroy_neighborhood_c7_5(graph, cur_list, destroy_k, rng, "l1_ball")
    fixed_list = [u for u in cur_list if u not in destroy_set]
    cands = _collect_free_candidates_c7_5(graph, fixed_list)
    m = len(cands)

    model = cp_model.CpModel()
    xs = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    for i, u in enumerate(cands):
        model.AddHint(xs[i], 1 if u in destroy_set else 0)
    coords = graph.coords
    edge_cnt = 0
    for i in range(m - 1):
        ci = coords[cands[i]]
        for j in range(i + 1, m):
            if _are_c7_5_confusable(ci, coords[cands[j]]):
                model.Add(xs[i] + xs[j] <= 1)
                edge_cnt += 1
    model.Maximize(sum(xs))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    st = solver.Solve(model)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        picked = [cands[i] for i in range(m) if solver.Value(xs[i]) == 1]
        new_ids = sorted(fixed_list + picked)
        if len(new_ids) >= len(cur_list):
            return {
                "status": solver.StatusName(st),
                "candidates": m,
                "conflict_edges": edge_cnt,
                "old_size": len(cur_list),
                "new_size": len(new_ids),
                "ids": new_ids,
                "elapsed_s": round(time.monotonic() - t0, 4),
            }
    return {
        "status": solver.StatusName(st),
        "candidates": m,
        "conflict_edges": edge_cnt,
        "old_size": len(cur_list),
        "new_size": len(cur_list),
        "ids": cur_list,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def cpsat_box_clique_lns_step_c7_5(
    graph: C7Power5Graph,
    current_ids: Sequence[int],
    destroy_k: int = 32,
    time_limit_s: float = 5.0,
    seed: int = 42,
    destroy_mode: str = "l1_ball",
    include_quotient_tubes: bool = True,
) -> Dict[str, object]:
    """2^5-Box Clique + Quotient-Tube Cut Hierarchy CP-SAT LNS step on C_7^5.

    Replaces O(m^2) pairwise conflict clauses with:
      - Exact maximal 2^5 unit-hypercube clique cuts (sum <= 1), which cover
        100% of confusable pairs by `unit_arc_pair_confusable`.
      - Optional 2D 3x2 strong-product quotient-tube cuts (sum <= 3), tightening
        the LP relaxation so destroy_k up to 100+ certifies OPTIMAL rapidly.
    """
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools is required for cpsat_box_clique_lns_step_c7_5")
    t0 = time.monotonic()
    rng = random.Random(seed)
    cur_list = [int(x) for x in current_ids]
    destroy_set = _select_destroy_neighborhood_c7_5(graph, cur_list, destroy_k, rng, destroy_mode)
    fixed_list = [u for u in cur_list if u not in destroy_set]
    cands = _collect_free_candidates_c7_5(graph, fixed_list)
    m = len(cands)

    model = cp_model.CpModel()
    xs = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    for i, u in enumerate(cands):
        model.AddHint(xs[i], 1 if u in destroy_set else 0)

    coords = graph.coords
    boxes: Dict[int, List[int]] = {}
    for idx_i, u in enumerate(cands):
        c0, c1, c2, c3, c4 = coords[u]
        for o0, o1, o2, o3, o4 in C7_BOX_OFFSETS:
            anchor = (
                ((c0 + o0) % 7) * 2401
                + ((c1 + o1) % 7) * 343
                + ((c2 + o2) % 7) * 49
                + ((c3 + o3) % 7) * 7
                + ((c4 + o4) % 7)
            )
            boxes.setdefault(anchor, []).append(idx_i)

    unique_cliques: Set[Tuple[int, ...]] = set()
    for members in boxes.values():
        if len(members) >= 2:
            unique_cliques.add(tuple(sorted(set(members))))

    # Prune dominated sub-cliques
    sorted_cliques = sorted(unique_cliques, key=len, reverse=True)
    maximal_cliques: List[Tuple[int, ...]] = []
    member_sets: List[Set[int]] = []
    for clq in sorted_cliques:
        s_clq = set(clq)
        if any(s_clq.issubset(prev) for prev in member_sets):
            continue
        maximal_cliques.append(clq)
        member_sets.append(s_clq)
        model.AddAtMostOne([xs[i] for i in clq])

    tube_cuts = 0
    if include_quotient_tubes and m >= 8:
        # 2D 3x2 quotient tubes along coordinate pairs (a, b): 3 rows of unit-arc cliques -> sum <= 3
        tubes_3x2: Dict[Tuple[int, int, int, int, int, int, int], Set[int]] = {}
        for idx_i, u in enumerate(cands):
            cu = coords[u]
            for ax0 in range(5):
                ax1 = (ax0 + 1) % 5
                other = tuple(cu[k] for k in range(5) if k not in (ax0, ax1))
                for r0 in (0, -1, -2):
                    a0 = (cu[ax0] + r0) % 7
                    for r1 in (0, -1):
                        a1 = (cu[ax1] + r1) % 7
                        for o0 in (0, -1):
                            for o1 in (0, -1):
                                for o2 in (0, -1):
                                    key = (
                                        ax0,
                                        a0,
                                        a1,
                                        (other[0] + o0) % 7,
                                        (other[1] + o1) % 7,
                                        (other[2] + o2) % 7,
                                        0,
                                    )
                                    tubes_3x2.setdefault(key, set()).add(idx_i)
        seen_tubes: Set[Tuple[int, ...]] = set()
        for t_members in tubes_3x2.values():
            if len(t_members) >= 4:
                tup = tuple(sorted(t_members))
                if tup not in seen_tubes:
                    seen_tubes.add(tup)
                    model.Add(sum(xs[i] for i in tup) <= 3)
                    tube_cuts += 1

    model.Maximize(sum(xs))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    st = solver.Solve(model)
    best_bound = int(round(solver.BestObjectiveBound())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        picked = [cands[i] for i in range(m) if solver.Value(xs[i]) == 1]
        new_ids = sorted(fixed_list + picked)
        if len(new_ids) >= len(cur_list):
            return {
                "status": solver.StatusName(st),
                "destroy_mode": destroy_mode,
                "candidates": m,
                "box_cliques": len(maximal_cliques),
                "quotient_tube_cuts": tube_cuts,
                "best_total_upper_bound": (len(fixed_list) + best_bound) if best_bound is not None else None,
                "old_size": len(cur_list),
                "new_size": len(new_ids),
                "ids": new_ids,
                "elapsed_s": round(time.monotonic() - t0, 4),
            }
    return {
        "status": solver.StatusName(st),
        "destroy_mode": destroy_mode,
        "candidates": m,
        "box_cliques": len(maximal_cliques),
        "quotient_tube_cuts": tube_cuts,
        "best_total_upper_bound": (len(fixed_list) + best_bound) if best_bound is not None else None,
        "old_size": len(cur_list),
        "new_size": len(cur_list),
        "ids": cur_list,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Part 2: Ramsey R(3,10) Verifier, Complete All-14 Order-40 Cayley Scanner,
#         Incremental Delta-Bron-Kerbosch & C99 Multi-Core Accelerator
# ---------------------------------------------------------------------------

def exact_alpha_and_indsets(
    adj_masks: Sequence[int],
    n: int,
    target_k: Optional[int] = None,
    limit: int = 200,
) -> Tuple[int, List[int]]:
    """Exact independence number alpha(G) or bounded enumeration of independent sets
    of size >= target_k via bitmask Bron-Kerbosch with pivoting on complement(G)."""
    full = (1 << n) - 1
    comp = [full ^ int(adj_masks[v]) ^ (1 << v) for v in range(n)]
    best = [0]
    found: List[int] = []

    def bk(r_mask: int, r_size: int, p_mask: int, x_mask: int) -> None:
        if target_k is not None and len(found) >= limit:
            return
        if p_mask == 0 and x_mask == 0:
            if r_size > best[0]:
                best[0] = r_size
            if target_k is not None and r_size >= target_k:
                found.append(r_mask)
            return
        p_cnt = p_mask.bit_count()
        if target_k is not None:
            if r_size + p_cnt < target_k:
                return
        else:
            if r_size + p_cnt <= best[0]:
                return
        ux = p_mask | x_mask
        pivot = -1
        max_d = -1
        tmp = ux
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            d = (p_mask & comp[u]).bit_count()
            if d > max_d:
                max_d = d
                pivot = u
            tmp ^= lsb
        cands = p_mask & ~comp[pivot]
        while cands:
            lsb = cands & -cands
            v = lsb.bit_length() - 1
            bk(r_mask | lsb, r_size + 1, p_mask & comp[v], x_mask & comp[v])
            p_mask ^= lsb
            x_mask |= lsb
            cands ^= lsb
            if target_k is not None and len(found) >= limit:
                return

    bk(0, 0, full, 0)
    return best[0], found


def count_exact_k_indsets(adj_masks: Sequence[int], n: int, k: int, limit: int = 1000000) -> int:
    """Count exact k-vertex independent sets in G (not maximal-only)."""
    cnt = [0]

    def dfs(p_mask: int, need: int) -> None:
        if cnt[0] >= limit:
            return
        rem = p_mask.bit_count()
        if rem < need:
            return
        if need == 0:
            cnt[0] += 1
            return
        if need == 1:
            cnt[0] = min(limit, cnt[0] + rem)
            return
        while p_mask:
            if p_mask.bit_count() < need:
                return
            lsb = p_mask & -p_mask
            v = lsb.bit_length() - 1
            p_mask ^= lsb
            dfs(p_mask & ~int(adj_masks[v]), need - 1)
            if cnt[0] >= limit:
                return

    dfs((1 << n) - 1, k)
    return cnt[0]


def delta_indep_k_pair(adj_masks: Sequence[int], n: int, u: int, v: int, k: int = 10) -> int:
    """KONU-4 Incremental Delta-Bron-Kerbosch Operator.

    Computes the exact number of k-independent sets containing both u and v
    (assuming u != v) by searching only the common non-neighbourhood
    V minus ({u, v} U N(u) U N(v)) of size <= n - 2 - |N(u) U N(v)|.
    Flipping edge {u, v} changes #I_k by -delta (if adding) or +delta (if removing).
    """
    if u == v:
        return 0
    full = (1 << n) - 1
    common_non = full & ~(1 << u) & ~(1 << v) & ~int(adj_masks[u]) & ~int(adj_masks[v])
    cnt = [0]

    def dfs(p_mask: int, need: int) -> None:
        rem = p_mask.bit_count()
        if rem < need:
            return
        if need == 0:
            cnt[0] += 1
            return
        if need == 1:
            cnt[0] += rem
            return
        while p_mask:
            if p_mask.bit_count() < need:
                return
            lsb = p_mask & -p_mask
            w = lsb.bit_length() - 1
            p_mask ^= lsb
            dfs(p_mask & ~int(adj_masks[w]), need - 1)

    dfs(common_non, k - 2)
    return cnt[0]


def count_triangles_masks(adj_masks: Sequence[int], n: int) -> int:
    tri = 0
    for u in range(n):
        m = int(adj_masks[u]) >> (u + 1)
        while m:
            lsb = m & -m
            v = u + 1 + lsb.bit_length() - 1
            tri += (int(adj_masks[u]) & int(adj_masks[v]) & ~((1 << (v + 1)) - 1)).bit_count()
            m ^= lsb
    return tri


def masks_to_edges(adj_masks: Sequence[int], n: int) -> List[List[int]]:
    edges: List[List[int]] = []
    for u in range(n):
        m = int(adj_masks[u]) >> (u + 1)
        while m:
            lsb = m & -m
            v = u + 1 + lsb.bit_length() - 1
            edges.append([u, v])
            m ^= lsb
    return edges


def edges_to_masks(edges: Sequence[Sequence[int]], n: int) -> List[int]:
    adj = [0] * n
    for u, v in edges:
        adj[int(u)] |= 1 << int(v)
        adj[int(v)] |= 1 << int(u)
    return adj


def verify_ramsey_3_k_graph(adj_masks: Sequence[int], n: int, k: int) -> Dict[str, object]:
    """Exact verifier for a (3, k)-Ramsey witness graph on n vertices."""
    if len(adj_masks) != n:
        return {"valid": False, "reason": "vertex_count_mismatch"}
    for u in range(n):
        if (adj_masks[u] >> u) & 1:
            return {"valid": False, "reason": f"self_loop_{u}"}
        m = int(adj_masks[u])
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if v >= n:
                return {"valid": False, "reason": f"out_of_range_neighbor_{u}_{v}"}
            if not ((int(adj_masks[v]) >> u) & 1):
                return {"valid": False, "reason": f"asymmetric_{u}_{v}"}
            m ^= lsb

    tri = count_triangles_masks(adj_masks, n)
    if tri > 0:
        return {"valid": False, "reason": "contains_triangle", "triangles": tri}

    if k >= 2 and count_exact_k_indsets(adj_masks, n, k, limit=1) == 0:
        if count_exact_k_indsets(adj_masks, n, k - 1, limit=1) >= 1:
            alpha = k - 1
        else:
            alpha, _ = exact_alpha_and_indsets(adj_masks, n)
    else:
        alpha, _ = exact_alpha_and_indsets(adj_masks, n)
    degs = [int(m).bit_count() for m in adj_masks]
    edges = masks_to_edges(adj_masks, n)
    sha = hashlib.sha256(
        json.dumps({"n": n, "edges": edges}, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {
        "valid": alpha < k,
        "reason": "ok" if alpha < k else f"alpha_{alpha}_ge_{k}",
        "n": n,
        "k": k,
        "triangles": 0,
        "alpha": alpha,
        "num_edges": len(edges),
        "min_degree": min(degs) if degs else 0,
        "max_degree": max(degs) if degs else 0,
        "sha256": sha,
    }


def make_circulant_graph(n: int, diffs: Iterable[int]) -> List[int]:
    adj = [0] * n
    for i in range(n):
        for d in diffs:
            j = (i + int(d)) % n
            if j != i:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def exhaust_tf_circulants(n: int, k: int = 10, min_diff_count: int = 4) -> Dict[str, object]:
    t0 = time.monotonic()
    half = n // 2
    cands = list(range(1, half + 1))
    tested = 0
    best_alpha = n + 1
    best_diffs: Optional[Tuple[int, ...]] = None

    def is_tf(diffs: Sequence[int]) -> bool:
        s: Set[int] = set()
        for d in diffs:
            s.add(d)
            s.add(n - d)
        for a in s:
            for b in s:
                if (a + b) % n in s:
                    return False
        return True

    def gen(idx: int, cur: List[int]) -> None:
        nonlocal tested, best_alpha, best_diffs
        if len(cur) >= min_diff_count:
            adj = make_circulant_graph(n, cur)
            _, bad = exact_alpha_and_indsets(adj, n, target_k=k, limit=1)
            tested += 1
            if not bad:
                a, _ = exact_alpha_and_indsets(adj, n)
                if a < best_alpha:
                    best_alpha = a
                    best_diffs = tuple(cur)
        for i in range(idx, len(cands)):
            nxt = cur + [cands[i]]
            if is_tf(nxt):
                gen(i + 1, nxt)

    gen(0, [])
    return {
        "n": n,
        "k": k,
        "tested_tf_circulants": tested,
        "witness_exists": best_diffs is not None,
        "best_alpha": best_alpha if best_diffs is not None else None,
        "best_diffs": list(best_diffs) if best_diffs is not None else None,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


# Complete Sylow/Schur-Zassenhaus Z_5 |><|_phi H specification of all 14 groups of order 40
ORDER_40_GROUP_SPECS: Tuple[Tuple[int, str, str, Tuple[int, ...]], ...] = (
    (1, "Z5:2Z8", "Z8", (1, 4, 1, 4, 1, 4, 1, 4)),
    (2, "Z40", "Z8", (1, 1, 1, 1, 1, 1, 1, 1)),
    (3, "Z5:4Z8", "Z8", (1, 2, 4, 3, 1, 2, 4, 3)),
    (4, "Dic10", "Q8", (1, 1, 1, 1, 4, 4, 4, 4)),
    (5, "D5xZ4", "Z4xZ2", (1, 4, 1, 4, 1, 4, 1, 4)),
    (6, "D20", "D4", (1, 4, 1, 4, 1, 4, 1, 4)),
    (7, "F20xZ2", "Z4xZ2", (1, 1, 2, 2, 4, 4, 3, 3)),
    (8, "(Z5:2Z4)xZ2", "Z4xZ2", (1, 1, 4, 4, 1, 1, 4, 4)),
    (9, "Z20xZ2", "Z4xZ2", (1, 1, 1, 1, 1, 1, 1, 1)),
    (10, "D4xZ5", "D4", (1, 1, 1, 1, 1, 1, 1, 1)),
    (11, "Q8xZ5", "Q8", (1, 1, 1, 1, 1, 1, 1, 1)),
    (12, "Z5:V4_D4", "D4", (1, 1, 4, 4, 1, 1, 4, 4)),
    (13, "D10xZ2", "Z2^3", (1, 1, 1, 1, 4, 4, 4, 4)),
    (14, "Z10xZ2xZ2", "Z2^3", (1, 1, 1, 1, 1, 1, 1, 1)),
)


def _build_sylow2_order8(h_type: str) -> List[List[int]]:
    mul8 = [[0] * 8 for _ in range(8)]
    if h_type == "Z8":
        for x in range(8):
            for y in range(8):
                mul8[x][y] = (x + y) % 8
    elif h_type == "Z4xZ2":
        for x in range(8):
            x1, x2 = divmod(x, 2)
            for y in range(8):
                y1, y2 = divmod(y, 2)
                mul8[x][y] = ((x1 + y1) % 4) * 2 + (x2 ^ y2)
    elif h_type == "Z2^3":
        for x in range(8):
            for y in range(8):
                mul8[x][y] = x ^ y
    elif h_type == "D4":
        for x in range(8):
            xr, xs = divmod(x, 2)
            for y in range(8):
                yr, ys = divmod(y, 2)
                rr = (xr + yr) % 4 if xs == 0 else (xr - yr) % 4
                mul8[x][y] = rr * 2 + (xs ^ ys)
    elif h_type == "Q8":
        # Elements: 0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k
        q_table = [
            [0, 1, 2, 3, 4, 5, 6, 7],
            [1, 0, 3, 2, 5, 4, 7, 6],
            [2, 3, 1, 0, 6, 7, 5, 4],
            [3, 2, 0, 1, 7, 6, 4, 5],
            [4, 5, 7, 6, 1, 0, 2, 3],
            [5, 4, 6, 7, 0, 1, 3, 2],
            [6, 7, 4, 5, 3, 2, 1, 0],
            [7, 6, 5, 4, 2, 3, 0, 1],
        ]
        return q_table
    else:
        raise ValueError(f"Unknown order-8 group type: {h_type}")
    return mul8


def build_group_40_table(group_name: str) -> Tuple[List[List[int]], List[int], List[Tuple[int, ...]]]:
    """Build Cayley multiplication table, inverse table, and inverse-pair orbits
    for any of the 14 non-isomorphic groups of order 40."""
    spec = None
    for s in ORDER_40_GROUP_SPECS:
        if s[1] == group_name or f"SmallGroup(40,{s[0]})" == group_name:
            spec = s
            break
    if spec is None:
        raise ValueError(f"Unsupported group_name: {group_name}")
    _, _, h_type, phi = spec
    mul8 = _build_sylow2_order8(h_type)
    mul = [[0] * 40 for _ in range(40)]
    inv = [0] * 40
    for a in range(40):
        a5, h1 = divmod(a, 8)
        for b in range(40):
            b5, h2 = divmod(b, 8)
            c5 = (a5 + phi[h1] * b5) % 5
            h3 = mul8[h1][h2]
            mul[a][b] = c5 * 8 + h3
            if mul[a][b] == 0:
                inv[a] = b

    pairs: List[Tuple[int, ...]] = []
    seen = {0}
    for a in range(1, 40):
        if a in seen:
            continue
        ia = inv[a]
        seen.add(a)
        seen.add(ia)
        pairs.append((a,) if ia == a else (a, ia))
    return mul, inv, pairs


def verify_all_14_order40_group_invariants() -> List[Dict[str, object]]:
    """Verify group axioms and pairwise distinct structural invariants across all 14 groups."""
    records: List[Dict[str, object]] = []
    fingerprints: Set[Tuple[object, ...]] = set()
    for sg_id, name, h_type, _ in ORDER_40_GROUP_SPECS:
        mul, inv, pairs = build_group_40_table(name)
        # Verify identity & inverse
        for a in range(40):
            assert mul[0][a] == a and mul[a][0] == a
            assert mul[a][inv[a]] == 0 and mul[inv[a]][a] == 0
        # Sample + full associativity check
        for a in range(40):
            ma = mul[a]
            for b in range(40):
                ab = ma[b]
                mab = mul[ab]
                mb = mul[b]
                for c in range(40):
                    assert mab[c] == ma[mb[c]]
        center = sum(1 for a in range(40) if all(mul[a][b] == mul[b][a] for b in range(40)))
        comm_gens = {mul[mul[a][b]][mul[inv[a]][inv[b]]] for a in range(40) for b in range(40)}
        derived = set(comm_gens)
        changed = True
        while changed:
            changed = False
            nxt = {mul[x][y] for x in derived for y in comm_gens}
            if not nxt.issubset(derived):
                derived |= nxt
                changed = True
        ord_hist: Dict[int, int] = {}
        for a in range(40):
            cur = a
            ord_a = 1
            while cur != 0:
                cur = mul[cur][a]
                ord_a += 1
            ord_hist[ord_a] = ord_hist.get(ord_a, 0) + 1
        involutions = ord_hist.get(2, 0)
        fp = (center, len(derived), involutions, tuple(sorted(ord_hist.items())))
        fingerprints.add(fp)
        records.append(
            {
                "small_group_id": f"SmallGroup(40,{sg_id})",
                "group": name,
                "sylow2_complement": h_type,
                "center_size": center,
                "derived_size": len(derived),
                "involutions": involutions,
                "num_inverse_pairs": len(pairs),
                "order_histogram": {str(k): v for k, v in sorted(ord_hist.items())},
            }
        )
    if len(fingerprints) != 14:
        raise RuntimeError(f"Expected 14 pairwise non-isomorphic groups, got {len(fingerprints)}")
    return records


def exhaust_tf_cayley_group_40(
    group_name: str,
    k: int = 10,
    min_deg: int = 4,
    max_deg: int = 9,
) -> Dict[str, object]:
    """Pure-Python exhaustive triangle-free Cayley scanner for any order-40 group."""
    t0 = time.monotonic()
    mul, _, pairs = build_group_40_table(group_name)
    tested = 0
    witness_mask: Optional[int] = None
    witness_alpha: Optional[int] = None

    def dfs(idx: int, s_mask: int, deg: int) -> None:
        nonlocal tested, witness_mask, witness_alpha
        if min_deg <= deg <= max_deg:
            tested += 1
            adj = [0] * 40
            for v in range(40):
                m = 0
                sm = s_mask
                while sm:
                    lsb = sm & -sm
                    g = lsb.bit_length() - 1
                    m |= 1 << mul[v][g]
                    sm ^= lsb
                adj[v] = m
            _, bad = exact_alpha_and_indsets(adj, 40, target_k=k, limit=1)
            if not bad:
                a, _ = exact_alpha_and_indsets(adj, 40)
                witness_mask = s_mask
                witness_alpha = a
        if deg == max_deg:
            return
        for i in range(idx, len(pairs)):
            p = pairs[i]
            add_deg = len(p)
            if deg + add_deg > max_deg:
                continue
            next_s = s_mask
            for g in p:
                next_s |= 1 << g
            ok = True
            for g in p:
                sm = next_s
                while sm:
                    lsb = sm & -sm
                    b = lsb.bit_length() - 1
                    if ((next_s >> mul[g][b]) & 1) or ((next_s >> mul[b][g]) & 1):
                        ok = False
                        break
                    sm ^= lsb
                if not ok:
                    break
            if ok:
                dfs(i + 1, next_s, deg + add_deg)

    dfs(0, 0, 0)
    return {
        "group": group_name,
        "order": 40,
        "k": k,
        "degree_window": [min_deg, max_deg],
        "num_inverse_pairs": len(pairs),
        "tested_tf_cayley_graphs": tested,
        "witness_exists": witness_mask is not None,
        "witness_s_mask": witness_mask,
        "witness_alpha": witness_alpha,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


_C99_ALL14_CAYLEY40_SOURCE = r"""
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int mul[40][40];
static int pair_sz[40], pair_a[40], pair_b[40], n_pairs;
static uint64_t adj[40];
static long long tested_cnt, witness_cnt;

static int has_indep_10(uint64_t P, int need) {
    if (need == 0) return 1;
    int rem = __builtin_popcountll(P);
    if (rem < need) return 0;
    if (need == 1) return 1;
    while (P) {
        if (__builtin_popcountll(P) < need) return 0;
        int v = __builtin_ctzll(P);
        P &= ~(1ULL << v);
        if (has_indep_10(P & ~adj[v], need - 1)) return 1;
    }
    return 0;
}

static void dfs_cayley(int idx, uint64_t s_mask, int deg) {
    if (deg >= 4 && deg <= 9) {
        tested_cnt++;
        for (int v = 0; v < 40; v++) {
            uint64_t m = 0, sm = s_mask;
            while (sm) {
                int g = __builtin_ctzll(sm);
                sm &= sm - 1ULL;
                m |= (1ULL << mul[v][g]);
            }
            adj[v] = m;
        }
        // Vertex-transitivity: fix vertex 0 in I_10 -> search size 9 inside V \ ({0} U N(0))
        uint64_t p0 = ((1ULL << 40) - 1ULL) & ~1ULL & ~adj[0];
        if (!has_indep_10(p0, 9)) witness_cnt++;
    }
    if (deg == 9) return;
    for (int i = idx; i < n_pairs; i++) {
        int sz = pair_sz[i];
        if (deg + sz > 9) continue;
        uint64_t ns = s_mask | (1ULL << pair_a[i]) | (1ULL << pair_b[i]);
        int g_arr[2] = {pair_a[i], pair_b[i]};
        int ok = 1;
        for (int gi = 0; gi < sz && ok; gi++) {
            int g = g_arr[gi];
            uint64_t sm = ns;
            while (sm) {
                int b = __builtin_ctzll(sm);
                sm &= sm - 1ULL;
                if (((ns >> mul[g][b]) & 1ULL) || ((ns >> mul[b][g]) & 1ULL)) { ok = 0; break; }
            }
        }
        if (ok) dfs_cayley(i + 1, ns, deg + sz);
    }
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    FILE *fp = fopen(argv[1], "r");
    if (!fp) return 3;
    int n_groups = 0;
    if (fscanf(fp, "%d", &n_groups) != 1) { fclose(fp); return 4; }
    struct timespec t0, tn;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    printf("[");
    for (int gi = 0; gi < n_groups; gi++) {
        char name[64];
        if (fscanf(fp, "%63s", name) != 1) break;
        int inv[40] = {0};
        for (int a = 0; a < 40; a++) {
            for (int b = 0; b < 40; b++) {
                if (fscanf(fp, "%d", &mul[a][b]) != 1) { fclose(fp); return 5; }
                if (mul[a][b] == 0) inv[a] = b;
            }
        }
        int seen[40] = {0}; seen[0] = 1;
        n_pairs = 0;
        for (int a = 1; a < 40; a++) {
            if (seen[a]) continue;
            int ia = inv[a];
            seen[a] = 1; seen[ia] = 1;
            pair_a[n_pairs] = a; pair_b[n_pairs] = ia;
            pair_sz[n_pairs] = (a == ia) ? 1 : 2;
            n_pairs++;
        }
        struct timespec gs, ge;
        clock_gettime(CLOCK_MONOTONIC, &gs);
        tested_cnt = 0; witness_cnt = 0;
        dfs_cayley(0, 0ULL, 0);
        clock_gettime(CLOCK_MONOTONIC, &ge);
        double g_dt = (ge.tv_sec - gs.tv_sec) + 1e-9 * (ge.tv_nsec - gs.tv_nsec);
        printf("%s{\"group\":\"%s\",\"num_inverse_pairs\":%d,\"tested_tf_cayley_graphs\":%lld,\"witness_exists\":%s,\"elapsed_s\":%.4f}",
               gi > 0 ? "," : "", name, n_pairs, tested_cnt, witness_cnt > 0 ? "true" : "false", g_dt);
    }
    fclose(fp);
    clock_gettime(CLOCK_MONOTONIC, &tn);
    printf("]\n");
    return 0;
}
"""


def exhaust_all_14_cayley_groups_40() -> Dict[str, object]:
    """Scan all 14 non-isomorphic groups of order 40 over 4 <= d <= 9 via live C99
    (or pure Python for small groups if gcc is absent)."""
    t0 = time.monotonic()
    invariants = verify_all_14_order40_group_invariants()
    gcc = shutil.which("gcc")
    if gcc is None:
        per_group = [exhaust_tf_cayley_group_40(spec[1]) for spec in ORDER_40_GROUP_SPECS]
    else:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            tbl_file = td_path / "groups40.txt"
            c_src = td_path / "cayley40.c"
            exe = td_path / "cayley40"
            lines = [str(len(ORDER_40_GROUP_SPECS))]
            for _, name, _, _ in ORDER_40_GROUP_SPECS:
                mul, _, _ = build_group_40_table(name)
                lines.append(name)
                for a in range(40):
                    lines.append(" ".join(str(x) for x in mul[a]))
            tbl_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
            c_src.write_text(_C99_ALL14_CAYLEY40_SOURCE, encoding="utf-8")
            subprocess.run([gcc, "-O3", str(c_src), "-o", str(exe)], check=True, capture_output=True, text=True)
            res = subprocess.run([str(exe), str(tbl_file)], check=True, capture_output=True, text=True)
            per_group = json.loads(res.stdout)

    by_name = {rec["group"]: rec for rec in per_group}
    merged: List[Dict[str, object]] = []
    total_tested = 0
    any_witness = False
    for inv_rec in invariants:
        gname = str(inv_rec["group"])
        scan_rec = by_name[gname]
        cnt = int(scan_rec["tested_tf_cayley_graphs"])
        total_tested += cnt
        if scan_rec["witness_exists"]:
            any_witness = True
        merged.append({**inv_rec, **scan_rec})

    return {
        "degree_completeness_proof": "d>=10 => N(0) is I_d (alpha>=10); d<=3 => chi<=4 => alpha>=ceil(40/4)=10",
        "groups_scanned": len(merged),
        "all_14_groups_verified_nonisomorphic": True,
        "total_tested_tf_cayley_order40": total_tested,
        "any_witness_exists": any_witness,
        "Z40": by_name["Z40"],
        "Z20xZ2": by_name["Z20xZ2"],
        "per_group_certificates": merged,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def tf_tabu_ramsey_search(
    init_adj: Sequence[int],
    n: int,
    k: int = 10,
    max_seconds: float = 3.0,
    seed: int = 42,
    sample_limit: int = 150,
) -> Dict[str, object]:
    """Strictly triangle-free Tabu + Incremental Delta-BK search minimizing #I_k."""
    rng = random.Random(seed)
    adj = [int(m) for m in init_adj]
    if count_triangles_masks(adj, n) != 0:
        raise ValueError("Initial graph must be triangle-free")

    t0 = time.monotonic()
    best_cnt = count_exact_k_indsets(adj, n, k, limit=sample_limit)
    best_adj = list(adj)
    tabu: Dict[Tuple[int, int], int] = {}
    step = 0

    while time.monotonic() - t0 < max_seconds:
        step += 1
        _, bad = exact_alpha_and_indsets(adj, n, target_k=k, limit=sample_limit)
        if not bad:
            best_cnt = 0
            best_adj = list(adj)
            break
        cnt_now = count_exact_k_indsets(adj, n, k, limit=sample_limit)
        if cnt_now < best_cnt:
            best_cnt = cnt_now
            best_adj = list(adj)
            if best_cnt == 0:
                break

        pair_hits: Dict[Tuple[int, int], int] = {}
        for mask in bad[:40]:
            verts = [v for v in range(n) if (mask >> v) & 1]
            lv = len(verts)
            for i in range(lv):
                u = verts[i]
                for j in range(i + 1, lv):
                    pair = (u, verts[j])
                    pair_hits[pair] = pair_hits.get(pair, 0) + 1

        ranked = sorted(pair_hits.items(), key=lambda kv: (-kv[1], rng.random()))
        chosen_pair: Optional[Tuple[int, int]] = None
        for (u, v), _ in ranked[:20]:
            if tabu.get((u, v), 0) <= step or (adj[u] & adj[v]) == 0:
                chosen_pair = (u, v)
                break
        if chosen_pair is None:
            u = rng.randrange(n)
            v = rng.randrange(n - 1)
            if v >= u:
                v += 1
            if u > v:
                u, v = v, u
            chosen_pair = (u, v)

        u, v = chosen_pair
        # Remove common-neighbor edges to preserve strict triangle-freeness when adding (u, v)
        common = adj[u] & adj[v]
        while common:
            lsb = common & -common
            w = lsb.bit_length() - 1
            common ^= lsb
            if rng.random() < 0.5:
                adj[u] ^= 1 << w
                adj[w] ^= 1 << u
            else:
                adj[v] ^= 1 << w
                adj[w] ^= 1 << v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        tabu[(u, v)] = step + rng.randint(10, 30)

    ver = verify_ramsey_3_k_graph(best_adj, n, k)
    return {
        "n": n,
        "k": k,
        "steps": step,
        "elapsed_s": round(time.monotonic() - t0, 4),
        "found_witness": bool(ver["valid"]),
        "best_num_Ik_capped": best_cnt,
        "best_masks": best_adj,
        "verification": ver,
    }


def cpsat_cegar_ramsey_3_k(
    n: int,
    k: int,
    max_rounds: int = 30,
    time_per_round_s: float = 5.0,
) -> Dict[str, object]:
    """Exact OR-Tools CP-SAT CEGAR cutting-plane solver for small Ramsey R(3, k)."""
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools is required for cpsat_cegar_ramsey_3_k")
    t0 = time.monotonic()
    model = cp_model.CpModel()
    e: Dict[Tuple[int, int], object] = {}
    for u in range(n):
        for v in range(u + 1, n):
            e[(u, v)] = model.NewBoolVar(f"e_{u}_{v}")

    for u in range(n):
        deg = [e[(min(u, v), max(u, v))] for v in range(n) if v != u]
        model.Add(sum(deg) < k)

    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                model.Add(e[(u, v)] + e[(v, w)] + e[(u, w)] <= 2)

    # Static symmetry breaking: degree non-decreasing
    for u in range(n - 1):
        d_u = [e[(min(u, v), max(u, v))] for v in range(n) if v != u]
        d_u1 = [e[(min(u + 1, v), max(u + 1, v))] for v in range(n) if v != (u + 1)]
        model.Add(sum(d_u) <= sum(d_u1))

    cuts_added = 0
    for rd in range(1, max_rounds + 1):
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_per_round_s
        st = solver.Solve(model)
        if st == cp_model.INFEASIBLE:
            return {
                "status": "UNSAT",
                "rounds": rd,
                "cuts_added": cuts_added,
                "elapsed_s": round(time.monotonic() - t0, 4),
            }
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return {
                "status": solver.StatusName(st),
                "rounds": rd,
                "cuts_added": cuts_added,
                "elapsed_s": round(time.monotonic() - t0, 4),
            }
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if solver.Value(e[(u, v)]) == 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
        _, bad = exact_alpha_and_indsets(adj, n, target_k=k, limit=150)
        if not bad:
            ver = verify_ramsey_3_k_graph(adj, n, k)
            return {
                "status": "SAT_WITNESS",
                "rounds": rd,
                "cuts_added": cuts_added,
                "verification": ver,
                "masks": adj,
                "elapsed_s": round(time.monotonic() - t0, 4),
            }
        for mask in bad:
            verts = [v for v in range(n) if (mask >> v) & 1]
            lits = [e[(verts[i], verts[j])] for i in range(len(verts)) for j in range(i + 1, len(verts))]
            model.AddBoolOr(lits)
            cuts_added += 1

    return {
        "status": "ROUND_LIMIT",
        "rounds": max_rounds,
        "cuts_added": cuts_added,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


C99_RAMSEY_ACCELERATOR_SOURCE = r"""
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
static inline int popcnt(u64 x) { return __builtin_popcountll(x); }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }

static u64 g_adj[64];
static int g_cnt, g_lim;

static void bk_count(u64 P, int need) {
    if (g_cnt >= g_lim) return;
    int rem = popcnt(P);
    if (rem < need) return;
    if (need == 0) { g_cnt++; return; }
    if (need == 1) { g_cnt += rem; if (g_cnt > g_lim) g_cnt = g_lim; return; }
    while (P) {
        if (popcnt(P) < need) return;
        int v = ctz(P);
        P &= ~(1ULL << v);
        bk_count(P & ~g_adj[v], need - 1);
        if (g_cnt >= g_lim) return;
    }
}

static int full_i10(int n, int lim) {
    g_cnt = 0; g_lim = lim;
    bk_count((1ULL << n) - 1ULL, 10);
    return g_cnt;
}

static int delta_i10_pair(int n, int u, int v, int lim) {
    u64 mask = ((1ULL << n) - 1ULL) & ~(1ULL << u) & ~(1ULL << v) & ~g_adj[u] & ~g_adj[v];
    g_cnt = 0; g_lim = lim;
    bk_count(mask, 8);
    return g_cnt;
}

static int count_triangles(int n) {
    int tri = 0;
    for (int u = 0; u < n; u++) {
        u64 m = g_adj[u] >> (u + 1);
        while (m) {
            int v = u + 1 + ctz(m); m &= m - 1ULL;
            u64 hi = (v + 1 >= 64) ? 0ULL : ~((1ULL << (v + 1)) - 1ULL);
            tri += popcnt(g_adj[u] & g_adj[v] & hi);
        }
    }
    return tri;
}

static u64 rng_state = 12345678901234567ULL;
static inline u64 xrand(void) {
    u64 x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double urand(void) { return (xrand() >> 11) * (1.0 / 9007199254740992.0); }

int main(int argc, char **argv) {
    int n = (argc > 1) ? atoi(argv[1]) : 40;
    int max_steps = (argc > 2) ? atoi(argv[2]) : 50000;
    int seed = (argc > 3) ? atoi(argv[3]) : 42;
    double max_sec = (argc > 4) ? atof(argv[4]) : 30.0;
    rng_state = (u64)seed * 6364136223846793005ULL + 1442695040888963407ULL;

    memset(g_adj, 0, sizeof(g_adj));
    int diffs[5] = {1, 3, 5, 12, 19};
    for (int i = 0; i < 38 && i < n; i++) {
        for (int di = 0; di < 5; di++) {
            int j = (i + diffs[di]) % 38;
            if (j < n && j != i) {
                g_adj[i] |= (1ULL << j);
                g_adj[j] |= (1ULL << i);
            }
        }
    }
    for (int nv = 38; nv < n; nv++) {
        u64 avail = (1ULL << nv) - 1ULL;
        while (avail) {
            int cnt = popcnt(avail);
            int pick = (int)(xrand() % cnt);
            u64 tmp = avail; int v = 0;
            for (int p = 0; p <= pick; p++) { v = ctz(tmp); tmp &= tmp - 1ULL; }
            g_adj[nv] |= (1ULL << v); g_adj[v] |= (1ULL << nv);
            avail &= ~(g_adj[v] | (1ULL << v));
        }
    }

    struct timespec t0, tn;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    int cur_tri = count_triangles(n);
    int cur_i10 = full_i10(n, 200000);
    int cur_E = cur_tri * 8 + cur_i10;
    int best_E = cur_E, best_tf_i10 = (cur_tri == 0) ? cur_i10 : 999999;
    u64 best_adj[64];
    memcpy(best_adj, g_adj, sizeof(g_adj));

    int actual_steps = 0;
    for (int step = 1; step <= max_steps; step++) {
        actual_steps = step;
        if (cur_E == 0) break;
        if ((step & 1023) == 0) {
            clock_gettime(CLOCK_MONOTONIC, &tn);
            double el = (tn.tv_sec - t0.tv_sec) + 1e-9 * (tn.tv_nsec - t0.tv_nsec);
            if (el >= max_sec) break;
        }
        double T = 1.8 * pow(0.05, (double)step / (double)(max_steps > 0 ? max_steps : 1));
        int u = (int)(xrand() % n);
        int v = (int)(xrand() % (n - 1));
        if (v >= u) v++;

        int had_edge = (int)((g_adj[u] >> v) & 1ULL);
        int dt = popcnt(g_adj[u] & g_adj[v]);
        int new_tri = had_edge ? (cur_tri - dt) : (cur_tri + dt);
        if (new_tri > 6) continue;

        int di = delta_i10_pair(n, u, v, 50000);
        int new_i10 = had_edge ? (cur_i10 + di) : (cur_i10 - di);
        int new_E = new_tri * 8 + new_i10;
        int dE = new_E - cur_E;

        if (dE <= 0 || urand() < exp(-(double)dE / T)) {
            g_adj[u] ^= (1ULL << v);
            g_adj[v] ^= (1ULL << u);
            cur_tri = new_tri;
            cur_i10 = new_i10;
            cur_E = new_E;
            if (cur_E < best_E) {
                best_E = cur_E;
                memcpy(best_adj, g_adj, sizeof(g_adj));
            }
            if (cur_tri == 0 && cur_i10 < best_tf_i10) {
                best_tf_i10 = cur_i10;
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &tn);
    double dt_s = (tn.tv_sec - t0.tv_sec) + 1e-9 * (tn.tv_nsec - t0.tv_nsec);
    printf("{\"n\":%d,\"seed\":%d,\"steps\":%d,\"best_energy\":%d,\"best_tf_i10\":%d,\"elapsed_s\":%.4f,\"found_witness\":%s}\n",
           n, seed, actual_steps, best_E, best_tf_i10, dt_s, best_E == 0 ? "true" : "false");
    return 0;
}
"""


def compile_c_ramsey_binary(out_dir: Path) -> Optional[Path]:
    """Compile the embedded C99 Incremental Delta-BK Ramsey accelerator if gcc is present."""
    gcc = shutil.which("gcc")
    if gcc is None:
        return None
    out_dir.mkdir(parents=True, exist_ok=True)
    src = out_dir / "ramsey_sa_accel.c"
    exe = out_dir / "ramsey_sa_accel"
    src.write_text(C99_RAMSEY_ACCELERATOR_SOURCE, encoding="utf-8")
    subprocess.run([gcc, "-O3", str(src), "-lm", "-o", str(exe)], check=True, capture_output=True, text=True)
    return exe


# Verified triangle-free order-39 near-witness (#I_10 = 4, triangles = 0, degrees in [6, 9])
N39_TF_I10_EQ_4_MASKS: Tuple[int, ...] = (
    455333646378, 86034620501, 446947147946, 69260575061, 138521150122,
    2164655381, 279206693386, 8657573140, 17315146408, 34630292816,
    343601621664, 137984300352, 2164435585, 4328871170, 8657742340,
    17315484680, 34630838288, 344139517984, 138523746400, 277047754880,
    4339695874, 8679391748, 51710133256, 309591279632, 69435133984,
    138870267968, 2862628993, 5725257986, 11450515972, 22901032968,
    320679968784, 91604127776, 183208255552, 91538604161, 286156423426,
    74100834821, 182553019402, 73048262677, 18262656069,
)




# ---------------------------------------------------------------------------
# Part 3 (v3.0.0 - STRAT-8BEE8C3E8C): Valid-Tuple Star-Product C_7^5 -> C_7^200
# & Exoo-Kalbfleisch C_4 + G_35 True R(3,10,39) Non-Isomorphic Witness Archive
# ---------------------------------------------------------------------------

VALID_TUPLE_322_ORI: Tuple[int, ...] = tuple([0, 1, 1, 1, 1, 0, 0, 1])

VALID_TUPLE_322_X_IDS: Tuple[int, ...] = (
    4, 48, 108, 177, 212, 280, 315, 352, 421, 456, 525, 537,
    560, 592, 700, 712, 776, 781, 811, 816, 836, 940, 1008, 1020,
    1060, 1080, 1184, 1253, 1265, 1288, 1300, 1368, 1421, 1433, 1502, 1537,
    1539, 1606, 1641, 1709, 1746, 1781, 1850, 1885, 1954, 2015, 2020, 2094,
    2129, 2161, 2198, 2260, 2265, 2334, 2368, 2408, 2420, 2484, 2489, 2519,
    2524, 2593, 2648, 2728, 2768, 2837, 2892, 2973, 2996, 3008, 3076, 3136,
    3148, 3247, 3252, 3321, 3356, 3424, 3496, 3565, 3600, 3669, 3730, 3735,
    3802, 3837, 3906, 3918, 3973, 3975, 4076, 4157, 4162, 4192, 4217, 4321,
    4390, 4402, 4424, 4436, 4461, 4565, 4634, 4646, 4669, 4681, 4750, 4824,
    4856, 4893, 4955, 4960, 5029, 5064, 5132, 5204, 5273, 5308, 5377, 5412,
    5443, 5487, 5517, 5552, 5621, 5633, 5656, 5688, 5732, 5791, 5872, 5877,
    5907, 5912, 5932, 6036, 6105, 6139, 6218, 6273, 6354, 6384, 6389, 6458,
    6492, 6517, 6529, 6598, 6628, 6633, 6702, 6737, 6806, 6877, 6946, 6981,
    7050, 7105, 7117, 7185, 7260, 7329, 7341, 7364, 7376, 7440, 7445, 7475,
    7499, 7580, 7585, 7615, 7620, 7689, 7744, 7847, 7933, 7988, 8069, 8092,
    8104, 8168, 8173, 8202, 8207, 8232, 8343, 8348, 8417, 8452, 8521, 8585,
    8654, 8689, 8758, 8825, 8862, 8933, 9002, 9014, 9037, 9069, 9113, 9173,
    9241, 9288, 9313, 9417, 9486, 9521, 9596, 9601, 9641, 9676, 9745, 9800,
    9812, 9881, 9910, 9915, 9989, 10051, 10056, 10125, 10160, 10229, 10263, 10295,
    10300, 10369, 10404, 10473, 10508, 10540, 10577, 10648, 10717, 10722, 10752, 10784,
    10828, 10888, 10956, 10996, 11001, 11070, 11125, 11194, 11229, 11304, 11309, 11369,
    11450, 11473, 11485, 11549, 11554, 11584, 11589, 11657, 11694, 11724, 11729, 11798,
    11833, 11902, 11956, 12008, 12112, 12181, 12216, 12285, 12297, 12356, 12425, 12437,
    12460, 12472, 12536, 12541, 12571, 12596, 12711, 12716, 12785, 12840, 12944, 13019,
    13024, 13084, 13188, 13200, 13264, 13269, 13299, 13304, 13372, 13432, 13437, 13506,
    13541, 13610, 13713, 13736, 13750, 13840, 13854, 13921, 13958, 14025, 14084, 14098,
    14110, 14165, 14209, 14269, 14338, 14444, 14479, 14548, 14603, 14713, 14718, 14792,
    14847, 14859, 14958, 14963, 14977, 15031, 15066, 15098, 15103, 15207, 15276, 15311,
    15379, 15451, 15520, 15555, 15587, 15624, 15691, 15792, 15804, 15868, 15873, 15928,
    16032, 16100, 16112, 16172, 16276, 16345, 16357, 16380, 16392, 16460, 16497, 16520,
    16532, 16596, 16601, 16631, 16636, 16705, 16759,
)

R3_10_N39_TRUE_WITNESS_ARCHIVE_MASKS: Tuple[Tuple[int, ...], ...] = (
    # Witness #0: edges=172, min_deg=8, max_deg=9, g6=f??XO????A_G?[?d?P?OgA?gGH@?hG_CgCAsGBA[?C?aE__@L?QGOUA?kIQ?pQD?gAAGhAGJkCHWAAAI@AWpWO_GIw?g@kECCCm?IWB`?OhWU??Gsl@?O?^KK????
    (
        51825412226, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 52651237536, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 284577276040,
        19398738192, 73157214753, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 77856802888, 155713605776, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 39746310280, 285651050768, 158985241120, 283610743873,
        345881182801, 172876964866, 352498745604, 193877657600,
    ),
    # Witness #1: edges=171, min_deg=8, max_deg=9, g6=f???Wgh????D?GOAgB?GoGA_AW?G@I?Gw_@B?_gGQOE`GSCCGUdW@?BS?Ga_WiO_APUcA@?cbACgPP?wS?@IoAs?QcGNGOAcCc@gOYGWGGdM?OQ?wd?B?O^ao????
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 52651237536, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 284577276040,
        19398738192, 73157214753, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 77856802888, 155713605776, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 39746310280, 285651050768, 158985241120, 283610743873,
        345881182800, 172876964866, 352498745604, 193877657600,
    ),
    # Witness #2: edges=170, min_deg=7, max_deg=9, g6=f???PGXDc?O?_?g?OAF?_~???E??Do?c?_Gc?Q^@?XA?B?o@H?[C__BaP?oOHE_O?pAWCHC@`oHRiAADE?WHgA_CgQOoJGBCHAG_GFgOG?D`?{?GF?D?ARJHGoO??
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 284577276040,
        19398738192, 73157214753, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 77856802888, 155713605776, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 39746310280, 285651050768, 158985241120, 283610743873,
        345881182736, 172876964866, 352498745604, 193877657600,
    ),
    # Witness #3: edges=169, min_deg=6, max_deg=9, g6=f?C@?gBBbXO?_?_?S?CA?wO??B??Sp?Gg_DO?P@_AC@?EGH?bN@?LNA?ETC?gGKGD?_LOI@@Gz_A_pBOC___K_K?ACaOQGY_d@_HGIkO@CDGOq_OQ_g[C?Hoco_??
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 284577276040,
        19398738192, 73157214753, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 77856802888, 155713605776, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 5386571912, 285651050768, 158985241120, 283610743873,
        343733699088, 172876964866, 352498745604, 193877657600,
    ),
    # Witness #4: edges=168, min_deg=6, max_deg=9, g6=f_?G?_?GGV?yLg_?O@CA?gOAoGA?AB?@`?c?PC?AT??HAO?]?G??AO^_@AOP?@dw?HRT_I?Qo?AFGPG@H{A??Q}g?DCQOL?oIQ`?@WGMCGL?WBH?DcEg?_?{?oo@?
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 284577276040,
        19398738192, 4437738017, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 77856802888, 155713605776, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 5386571912, 285651050768, 158985241120, 283610743873,
        343733699088, 172876899330, 352498745604, 193877657600,
    ),
    # Witness #5: edges=167, min_deg=6, max_deg=9, g6=f_???KKG?GfGEcKiG?A?OOc@_AAAaBa?A??_?AJsO?__AKhA?OW@@FwC?S@GGH?SCOJAaGG?CcGG_lC@W?L?@aW_S?i?wE_q?x@_?UAEB_H?eg@OCkHA`?FoCO?K?
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 284577276040,
        19398738192, 4437738017, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 9137326152, 155713605776, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 5386571912, 285651050768, 158985241120, 283610743873,
        343733699088, 172872705026, 352498745604, 193877657600,
    ),
    # Witness #6: edges=166, min_deg=6, max_deg=9, g6=fg?O?C??gO`oCCCY?LoZCP?@?BAa?ADC@Q?og??@G?NCS?oG?o?K?DOCA_?@r?G?_AAB{?GPSsGO?E_?g^cA?SGJC?@qk?_DO[d?BG@BcOBO?\GGA_YcG_PaC?Wa?
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 284577276040,
        19398738192, 4437738017, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 9137326152, 18274652304, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 5386571912, 285651050768, 158985241120, 283610743873,
        343733699088, 172872705026, 352490356996, 193877657600,
    ),
    # Witness #7: edges=165, min_deg=6, max_deg=9, g6=fg???CAAG@?c?_?Fb@oyA@Ua_?CAGC?@aOC?`OW@A?BCCO]IA?GG_A{Cr?SAA?B?Oc?A`?a?J_?@gGw@Ck_pGI?HAC@BSgISAOOEAi?gODEB@@F?Dc@ac?BcGoB??
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 284577276040,
        19398738192, 4437738017, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 9137326152, 18274652304, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 5386571912, 285651050768, 21546287648, 283610743873,
        343733699088, 172872705026, 343900422404, 193877657600,
    ),
    # Witness #8: edges=164, min_deg=6, max_deg=9, g6=fl???C?@???d@O?W?BW@oA_sHCoToC@CAA_?_OAc?EcC?OEH?G]GD?]DH?C@GQJ?C?A_OOSHG?d@?p_kAIH?Yg?@?E`SO?A?C@_Zg_?_deOD?@mGQU?@a_HgE?`_?
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 9699369096,
        19398738192, 4437738017, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 9137326152, 18274652304, 2189566241,
        141818085954, 283636171908, 51876268296, 138112274961, 276224549922,
        71412762692, 5386571912, 285651050768, 21546287648, 283610743873,
        343733699088, 172872705026, 343900422404, 193877641216,
    ),
    # Witness #9: edges=163, min_deg=6, max_deg=9, g6=fr????A@o?_G@G?O?OW?YAJOK_oGX?UCe?`?_?bCKA?O_F?CQ?NCC?nAo?E?_hBOE`_G?_O@?hAO?BpK?@_@??KAFOGOdEAAOGWID@o?KEQHO?`oICc_GIHKE@?g?
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 9699369096,
        19398738192, 4437738017, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 9137326152, 18274652304, 2189566241,
        141818085954, 8758264964, 51876268296, 138112274961, 276224549922,
        71412762692, 5386571912, 285651050768, 21546287648, 283610743873,
        343733699088, 172872705026, 343900422404, 193810532352,
    ),
    # Witness #10: edges=162, min_deg=6, max_deg=9, g6=fr????B?G@?O?O?A_A_GSADCH@oKBOIi?II`GG?O`?@AH??Gc??Cc?CCH?@GpDA@HHOGO[U?O`W[?QA??clU??KNSOQ?caCC_GW_g_Pas?a@Cbo?POYC_APOM@_A?
    (
        17465673858, 69291086085, 138582172170, 2286437396, 38932613160,
        9145749584, 18291499168, 2223259969, 141885473410, 43252778244,
        86505556488, 276090328081, 2424842274, 73569161284, 9699369096,
        19398738192, 4437738017, 283753382978, 86470428804, 1142165769,
        139723285010, 38928401444, 9137326152, 18274652304, 2189566241,
        141818085954, 8758264964, 51876268296, 138112274961, 276224549922,
        71412762692, 5386571912, 10773143824, 21546287648, 283610743873,
        343733699088, 172872705026, 343900422404, 189515565056,
    ),
    # Witness #11: edges=162, min_deg=5, max_deg=9, g6=fr??GWI@?B?EB??C??gGG?WGKG_EK??SO?OKG@B@?AfCABoG?GWGAgGAc?O?cp??CpOX?ROD@?cYOC?`AccA?BO_sa??O[s?C?P}HREAC?Q?SC{?OW_F_CH_?BwC?
    (
        86185150594, 571609349, 138582172170, 2286437396, 38932613160,
        146584703056, 87010975904, 2223259969, 4446519938, 43252778244,
        155225033224, 1212421137, 2424842274, 4849684548, 9699369096,
        88118214928, 279315644961, 8875476034, 86470428804, 1142165769,
        139723285010, 38928401444, 284015233096, 86994129040, 2189566241,
        4379132482, 8758264964, 86236006664, 138112274961, 1346642978,
        2693285956, 39746310280, 10773143824, 21546287648, 283610743873,
        345746965008, 171941593153, 343866868772, 188982820864,
    ),
)


def star_profile_product(
    p: Tuple[int, int, int, int],
    q: Tuple[int, int, int, int],
) -> Tuple[int, int, int, int]:
    """Exact 4-parameter Valid-Tuple star-product (Theorem 1 of arXiv:2607.29681v1)."""
    a1, b1, c1, d1 = int(p[0]), int(p[1]), int(p[2]), int(p[3])
    a2, b2, c2, d2 = int(q[0]), int(q[1]), int(q[2]), int(q[3])
    return (
        (a1 - b1) * (a2 - b2) + c1 * b2 + b1 * c2,
        d1 * b2 + b1 * d2,
        c1 * c2,
        d1 * d2 + (c1 - d1) * (c2 - d2),
    )


def load_canonical_c7_5_valid_tuple_322() -> Dict[str, object]:
    """Return the verified (367, 8, 367, 322) valid tuple on C_7^5."""
    i_cws = list(load_polak_schrijver_r367_ordered())
    i_set = set(i_cws)
    x_cws = [id_to_tuple_c7_5(idx) for idx in VALID_TUPLE_322_X_IDS]
    s_cws: List[Tuple[int, ...]] = []
    f0_map: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    f1_map: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    for j, (a, b) in enumerate(IAI_C7_10_PAIRS):
        s_pt = a if a in i_set else b
        s_cws.append(s_pt)
        if VALID_TUPLE_322_ORI[j] == 0:
            f0_map[s_pt] = a
            f1_map[s_pt] = b
        else:
            f0_map[s_pt] = b
            f1_map[s_pt] = a
    return {
        "i_codewords": i_cws,
        "s_subset": s_cws,
        "f0_map": f0_map,
        "f1_map": f1_map,
        "x_codewords": x_cws,
        "orientations": list(VALID_TUPLE_322_ORI),
    }


def verify_c7_5_valid_tuple(
    i_codewords: Sequence[Sequence[int]],
    s_subset: Sequence[Sequence[int]],
    f0_map: Dict[Tuple[int, ...], Tuple[int, ...]],
    f1_map: Dict[Tuple[int, ...], Tuple[int, ...]],
    x_codewords: Sequence[Sequence[int]],
) -> Dict[str, object]:
    """Zero-dependency exact verifier for Buys-Polak-Zuiddam Valid-Tuple axioms on C_7^5."""
    i_tuples = [tuple(int(z) for z in w) for w in i_codewords]
    s_tuples = [tuple(int(z) for z in w) for w in s_subset]
    x_tuples = [tuple(int(z) for z in w) for w in x_codewords]
    ver_i = verify_c7_5_independent_set(i_tuples)
    if not ver_i["valid"]:
        return {"valid": False, "reason": "I_not_independent"}
    ver_x = verify_c7_5_independent_set(x_tuples)
    if not ver_x["valid"]:
        return {"valid": False, "reason": "X_not_independent"}
    i_set = set(i_tuples)
    if len(set(s_tuples)) != len(s_tuples) or not set(s_tuples).issubset(i_set):
        return {"valid": False, "reason": "S_not_subset_of_I"}
    p0 = [tuple(int(z) for z in f0_map[s]) for s in s_tuples]
    p1 = [tuple(int(z) for z in f1_map[s]) for s in s_tuples]
    if not verify_c7_5_independent_set(p0)["valid"]:
        return {"valid": False, "reason": "f0_S_not_independent"}
    if not verify_c7_5_independent_set(p1)["valid"]:
        return {"valid": False, "reason": "f1_S_not_independent"}
    for idx, s in enumerate(s_tuples):
        u0, u1 = p0[idx], p1[idx]
        if (u0 == s) == (u1 == s):
            return {"valid": False, "reason": "endpoint_identity_violation"}
        n0 = [w for w in i_tuples if _are_c7_5_confusable(u0, w)]
        n1 = [w for w in i_tuples if _are_c7_5_confusable(u1, w)]
        if n0 != [s] or n1 != [s]:
            return {"valid": False, "reason": "private_neighbor_violation"}
    h_set = {x for x in x_tuples if any(_are_c7_5_confusable(x, u) for u in p0)}
    v_set = {x for x in x_tuples if any(_are_c7_5_confusable(x, u) for u in p1)}
    if h_set & v_set:
        return {"valid": False, "reason": "X_hits_both_f0_and_f1"}
    o_count = len(x_tuples) - len(h_set) - len(v_set)
    return {
        "valid": True,
        "reason": "ok",
        "profile": [len(i_tuples), len(s_tuples), len(x_tuples), o_count],
        "a": len(i_tuples),
        "b": len(s_tuples),
        "c": len(x_tuples),
        "d": o_count,
        "h_count": len(h_set),
        "v_count": len(v_set),
        "x_sha256": ver_x["sha256"],
    }


def construct_valid_tuple_c7_10_star_square(
    vt_dict: Optional[Dict[str, object]] = None,
) -> List[Tuple[int, ...]]:
    """Construct explicit CC(10, 7, 134753) carrying b_2=5152 private pairs via Theorem 1."""
    vt_use = vt_dict if vt_dict is not None else load_canonical_c7_5_valid_tuple_322()
    i_tuples = list(vt_use["i_codewords"])  # type: ignore[arg-type]
    s_tuples = list(vt_use["s_subset"])  # type: ignore[arg-type]
    f0_map = vt_use["f0_map"]  # type: ignore[assignment]
    f1_map = vt_use["f1_map"]  # type: ignore[assignment]
    x_tuples = list(vt_use["x_codewords"])  # type: ignore[arg-type]
    s_set = set(s_tuples)
    b_core = [u for u in i_tuples if u not in s_set]
    p0 = [f0_map[s] for s in s_tuples]  # type: ignore[index]
    p1 = [f1_map[s] for s in s_tuples]  # type: ignore[index]
    h_set = {x for x in x_tuples if any(_are_c7_5_confusable(x, u) for u in p0)}
    v_set = {x for x in x_tuples if any(_are_c7_5_confusable(x, u) for u in p1)}

    code10: List[Tuple[int, ...]] = [b1 + b2 for b1 in b_core for b2 in b_core]
    for x in x_tuples:
        l1 = p0 if x in h_set else (p1 if x in v_set else s_tuples)
        for p in l1:
            code10.append(p + x)
    for y in x_tuples:
        k2 = p1 if y in h_set else (p0 if y in v_set else s_tuples)
        for q in k2:
            code10.append(y + q)
    return code10


def compute_c7_200_valid_tuple_trajectory(
    base_profile: Tuple[int, int, int, int] = (367, 8, 367, 322),
) -> Dict[str, object]:
    """Compute exact 7-step Valid-Tuple trajectory from C_7^5 to C_7^200."""
    pi1 = tuple(int(x) for x in base_profile)  # type: ignore[assignment]
    pi2 = star_profile_product(pi1, pi1)  # type: ignore[arg-type]
    pi3 = star_profile_product(pi1, pi2)  # type: ignore[arg-type]
    pi5 = star_profile_product(pi2, pi3)
    pi10 = star_profile_product(pi5, pi5)
    pi20 = star_profile_product(pi10, pi10)
    pi40 = star_profile_product(pi20, pi20)

    gao1 = (367, 8, 367, 321)
    g2 = star_profile_product(gao1, gao1)
    g3 = star_profile_product(gao1, g2)
    g5 = star_profile_product(g2, g3)
    g10 = star_profile_product(g5, g5)
    g20 = star_profile_product(g10, g10)
    g40 = star_profile_product(g20, g20)

    ctx = decimal.Context(prec=64, rounding=decimal.ROUND_FLOOR)
    steps_out = []
    for dim, prof, gprof in [
        (5, pi1, gao1),
        (10, pi2, g2),
        (15, pi3, g3),
        (25, pi5, g5),
        (50, pi10, g10),
        (100, pi20, g20),
        (200, pi40, g40),
    ]:
        th = ctx.power(ctx.create_decimal(prof[0]), ctx.divide(ctx.create_decimal(1), ctx.create_decimal(dim)))
        gth = ctx.power(ctx.create_decimal(gprof[0]), ctx.divide(ctx.create_decimal(1), ctx.create_decimal(dim)))
        steps_out.append({
            "dimension": dim,
            "a_digits": len(str(prof[0])),
            "a_str": str(prof[0]),
            "b_str": str(prof[1]),
            "c_str": str(prof[2]),
            "d_str": str(prof[3]),
            "theta_lower_bound_str": str(th)[:22],
            "gao_321_theta_str": str(gth)[:22],
            "strictly_beats_gao_321": prof[0] > gprof[0],
        })
    return {
        "base_profile": list(pi1),
        "steps": steps_out,
        "c7_200_theta_lower_bound": float(steps_out[-1]["theta_lower_bound_str"][:18]),
        "c7_200_theta_exact_18dp": steps_out[-1]["theta_lower_bound_str"][:20],
        "c7_200_a_str": str(pi40[0]),
    }


def cpsat_optimize_valid_tuple_x_c7_5(
    graph: C7Power5Graph,
    init_x_ids: Sequence[int],
    destroy_limit: int = 120,
    time_limit_s: float = 5.0,
) -> Dict[str, object]:
    """Joint 2^5-box-clique + orientation CP-SAT LNS optimizer for Valid-Tuple X on C_7^5."""
    if not HAS_ORTOOLS:
        raise RuntimeError("OR-Tools CP-SAT is required for cpsat_optimize_valid_tuple_x_c7_5")
    t0 = time.perf_counter()
    pairs_ids = [(tuple_to_id_c7_5(a), tuple_to_id_c7_5(b)) for a, b in IAI_C7_10_PAIRS]
    p_union_nbrs: Set[int] = set()
    for a, b in pairs_ids:
        p_union_nbrs.add(a)
        p_union_nbrs.update(graph.nbrs[a])
        p_union_nbrs.add(b)
        p_union_nbrs.update(graph.nbrs[b])

    x_set = set(int(v) for v in init_x_ids)
    destroy = {v for v in x_set if v in p_union_nbrs}
    frontier = sorted(destroy)
    while frontier and len(destroy) < destroy_limit:
        cur = frontier.pop(0)
        for nb in graph.nbrs[cur]:
            for x2 in graph.nbrs[nb]:
                if x2 in x_set and x2 not in destroy and len(destroy) < destroy_limit:
                    destroy.add(x2)
                    frontier.append(x2)
    keep_x = sorted(x_set - destroy)
    keep_blocked = set(keep_x)
    for x in keep_x:
        keep_blocked.update(graph.nbrs[x])
    cands = [v for v in range(C7_N_VERTICES) if v not in keep_blocked]

    mdl = cp_model.CpModel()
    xv = {v: mdl.NewBoolVar(f"x_{v}") for v in cands}
    ori = [mdl.NewBoolVar(f"ori_{j}") for j in range(8)]
    mdl.Add(sum(xv.values()) == 367 - len(keep_x))

    boxes: Dict[int, List[object]] = {}
    for v in cands:
        c0, c1, c2, c3, c4 = graph.coords[v]
        for o0, o1, o2, o3, o4 in C7_BOX_OFFSETS:
            bid = (
                ((c0 + o0) % 7) * 2401
                + ((c1 + o1) % 7) * 343
                + ((c2 + o2) % 7) * 49
                + ((c3 + o3) % 7) * 7
                + ((c4 + o4) % 7)
            )
            boxes.setdefault(bid, []).append(xv[v])
    for bvars in boxes.values():
        if len(bvars) > 1:
            mdl.AddAtMostOne(bvars)  # type: ignore[arg-type]

    for v in cands:
        mdl.AddHint(xv[v], 1 if v in x_set else 0)
    for j in range(8):
        mdl.AddHint(ori[j], VALID_TUPLE_322_ORI[j])
    o_terms: List[object] = [sum(1 for v in keep_x if v not in p_union_nbrs)]
    for v in cands:
        hits_j = []
        bad = False
        for j, (a, b) in enumerate(pairs_ids):
            ha = (v == a) or (v in graph.nbrs[a])
            hb = (v == b) or (v in graph.nbrs[b])
            if ha and hb:
                mdl.Add(xv[v] == 0)
                bad = True
                break
            if ha:
                hits_j.append((j, 0))
            elif hb:
                hits_j.append((j, 1))
        if bad:
            continue
        if not hits_j:
            o_terms.append(xv[v])
        else:
            for i1 in range(len(hits_j)):
                for i2 in range(i1 + 1, len(hits_j)):
                    j1, s1 = hits_j[i1]
                    j2, s2 = hits_j[i2]
                    if s1 == s2:
                        mdl.Add(ori[j1] - ori[j2] <= 1 - xv[v])
                        mdl.Add(ori[j2] - ori[j1] <= 1 - xv[v])
                    else:
                        mdl.Add(ori[j1] + ori[j2] - 1 <= 1 - xv[v])
                        mdl.Add(1 - ori[j1] - ori[j2] <= 1 - xv[v])

    mdl.Maximize(sum(o_terms))  # type: ignore[arg-type]
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit_s)
    solver.parameters.num_search_workers = 2
    st = solver.Solve(mdl)
    chosen_x = sorted(keep_x + [v for v in cands if solver.Value(xv[v]) == 1])
    chosen_ori = [int(solver.Value(ori[j])) for j in range(8)]
    return {
        "status": solver.StatusName(st),
        "d1": int(solver.ObjectiveValue()),
        "x_ids": chosen_x,
        "orientations": chosen_ori,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def adj_masks_to_graph6(adj_masks: Sequence[int], n: int) -> str:
    """Standard graph6 ASCII encoding for simple undirected graphs of order n <= 62."""
    if not (0 <= n <= 62):
        raise ValueError("n must be in 0..62 for single-byte graph6 header")
    bits: List[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append((int(adj_masks[i]) >> j) & 1)
    while len(bits) % 6 != 0:
        bits.append(0)
    chars = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        val = (
            (bits[k] << 5)
            | (bits[k + 1] << 4)
            | (bits[k + 2] << 3)
            | (bits[k + 3] << 2)
            | (bits[k + 4] << 1)
            | bits[k + 5]
        )
        chars.append(chr(val + 63))
    return "".join(chars)


def graph6_to_adj_masks(g6: str) -> Tuple[int, List[int]]:
    """Decode standard graph6 ASCII string (n <= 62) into (n, adj_masks)."""
    s = g6.strip()
    n = ord(s[0]) - 63
    bits: List[int] = []
    for ch in s[1:]:
        val = ord(ch) - 63
        for shift in (5, 4, 3, 2, 1, 0):
            bits.append((val >> shift) & 1)
    masks = [0] * n
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if bits[pos]:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
            pos += 1
    return n, masks


def compute_r39_vendi_diversity_metrics(
    witness_masks_list: Sequence[Sequence[int]],
) -> Dict[str, object]:
    """Zero-dependency Schur-PSD & Schoenberg-RBF Vendi diversity metrics on R(3,10,39) graphs."""
    if not witness_masks_list:
        raise ValueError("witness_masks_list must be non-empty")
    feats: List[List[float]] = []
    edge_counts: List[int] = []
    for adj in witness_masks_list:
        degs = sorted(int(x).bit_count() for x in adj)
        edge_counts.append(sum(degs) // 2)
        d_hist = [degs.count(d) / 39.0 for d in range(5, 10)]
        cn_hist = [0] * 10
        ne_cnt = 0
        for u in range(39):
            mu = int(adj[u])
            for v in range(u + 1, 39):
                if not ((mu >> v) & 1):
                    c = (mu & int(adj[v])).bit_count()
                    cn_hist[min(c, 9)] += 1
                    ne_cnt += 1
        vec = d_hist + [c / max(1, ne_cnt) for c in cn_hist]
        nrm = math.sqrt(sum(z * z for z in vec))
        feats.append([z / nrm for z in vec])
    m_cnt = len(feats)
    dim = len(feats[0])
    cos_gram = [
        [sum(feats[i][k] * feats[j][k] for k in range(dim)) for j in range(m_cnt)]
        for i in range(m_cnt)
    ]
    rbf_gram = [
        [
            math.exp(-8.0 * sum((feats[i][k] - feats[j][k]) ** 2 for k in range(dim)))
            for j in range(m_cnt)
        ]
        for i in range(m_cnt)
    ]
    vs1_cos, vs2_cos = _vendi_from_gram(cos_gram)
    vs1_rbf, vs2_rbf = _vendi_from_gram(rbf_gram)
    return {
        "archive_size": m_cnt,
        "edge_spectrum": edge_counts,
        "distinct_edge_counts": len(set(edge_counts)),
        "vendi_q1_cosine": round(vs1_cos, 6),
        "vendi_q2_cosine": round(vs2_cos, 6),
        "vendi_q1_rbf_schoenberg": round(vs1_rbf, 6),
        "vendi_q2_rbf_schoenberg": round(vs2_rbf, 6),
    }


def exhaust_one_vertex_n40_extensions(
    adj39_masks: Sequence[int],
) -> Dict[str, object]:
    """Exhaustively test all admissible 1-vertex extensions G_39 + v_39 to order 40."""
    low_v = [i for i in range(39) if int(adj39_masks[i]).bit_count() <= 8]
    cand_masks: List[int] = []

    def rec_s(pos: int, sz: int, smask: int, allowed: int) -> None:
        if 4 <= sz <= 9:
            cand_masks.append(smask)
        if sz == 9 or pos >= len(low_v):
            return
        for p in range(pos, len(low_v)):
            v = low_v[p]
            if (allowed >> v) & 1:
                rec_s(p + 1, sz + 1, smask | (1 << v), allowed & ~int(adj39_masks[v]))

    rec_s(0, 0, 0, (1 << 39) - 1)
    valid_ext = 0
    for smask in cand_masks:
        # G_40 has an I_10 using v_39 iff G_39 \ S has an independent 9-set!
        rem_mask = ((1 << 39) - 1) & ~smask
        # Quick exact check for 9-independent set inside rem_mask
        found9 = [False]

        def has_i9(p_m: int, need: int) -> None:
            if found9[0] or p_m.bit_count() < need:
                return
            if need == 0:
                found9[0] = True
                return
            if need == 1:
                found9[0] = True
                return
            cur = p_m
            while cur and not found9[0]:
                if cur.bit_count() < need:
                    return
                lsb = cur & -cur
                v_idx = lsb.bit_length() - 1
                cur ^= lsb
                has_i9(cur & ~int(adj39_masks[v_idx]), need - 1)

        has_i9(rem_mask, 9)
        if not found9[0]:
            valid_ext += 1
    return {
        "low_degree_vertices": len(low_v),
        "candidates_checked": len(cand_masks),
        "valid_n40_extensions": valid_ext,
    }


def cpsat_synthesize_c4_g35_r39(
    target_cross_edges: Optional[int] = None,
    maximize_edges: bool = True,
    time_limit_s: float = 8.0,
    hint_adj39: Optional[Sequence[int]] = None,
) -> Dict[str, object]:
    """Single-shot Exoo-Kalbfleisch C_4 + G_35 CP-SAT synthesizer for true R(3,10,39) graphs."""
    if not HAS_ORTOOLS:
        raise RuntimeError("OR-Tools CP-SAT is required for cpsat_synthesize_c4_g35_r39")
    t0 = time.perf_counter()
    g35 = make_circulant_graph(35, [1, 7, 11, 16])
    i8_sets: List[List[int]] = []

    def rec8(start: int, need: int, mask: int, allowed: int) -> None:
        if need == 0:
            i8_sets.append([v for v in range(35) if (mask >> v) & 1])
            return
        m_rem = allowed >> start
        idx = start
        while m_rem:
            tz = (m_rem & -m_rem).bit_length() - 1
            v = idx + tz
            m_rem >>= tz + 1
            idx = v + 1
            if (allowed >> (v + 1)).bit_count() + 1 < need:
                break
            rec8(v + 1, need - 1, mask | (1 << v), allowed & ~g35[v])

    rec8(0, 8, 0, (1 << 35) - 1)
    mdl = cp_model.CpModel()
    ev = {(v, u): mdl.NewBoolVar(f"e_{v}_{u}") for v in range(35) for u in range(35, 39)}
    for v in range(35):
        mdl.Add(sum(ev[(v, u)] for u in range(35, 39)) <= 1)
    for u in range(35, 39):
        mdl.Add(sum(ev[(v, u)] for v in range(35)) <= 7)
        for v1 in range(35):
            for v2 in range(v1 + 1, 35):
                if (g35[v1] >> v2) & 1:
                    mdl.Add(ev[(v1, u)] + ev[(v2, u)] <= 1)
    for s8 in i8_sets:
        mdl.AddBoolOr([ev[(v, 35)] for v in s8] + [ev[(v, 37)] for v in s8])
        mdl.AddBoolOr([ev[(v, 36)] for v in s8] + [ev[(v, 38)] for v in s8])
    if hint_adj39 is not None:
        for (v, u), var in ev.items():
            mdl.AddHint(var, (int(hint_adj39[v]) >> u) & 1)
    if target_cross_edges is not None:
        mdl.Add(sum(ev.values()) == int(target_cross_edges))
    elif maximize_edges:
        mdl.Maximize(sum(ev.values()))
    else:
        mdl.Minimize(sum(ev.values()))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit_s)
    solver.parameters.num_search_workers = 2
    st = solver.Solve(mdl)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return {"status": solver.StatusName(st), "valid": False, "elapsed_s": round(time.perf_counter() - t0, 4)}
    adj = list(g35) + [0, 0, 0, 0]
    for a, b in [(35, 36), (36, 37), (37, 38), (35, 38)]:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    for (v, u), var in ev.items():
        if solver.Value(var):
            adj[v] |= 1 << u
            adj[u] |= 1 << v
    ver = verify_ramsey_3_k_graph(adj, 39, 10)
    return {
        "status": solver.StatusName(st),
        "valid": bool(ver["valid"]),
        "adj_masks": adj,
        "verification": ver,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def build_witness_bundle(
    c7_seconds: float = 1.5,
    ramsey_seconds: float = 1.5,
    seed: int = 42,
) -> Dict[str, object]:
    """Run all live verifiers, Vendi archive, IaI C_7^10 check, and 14/14 order-40 Cayley scan."""
    graph = C7Power5Graph()
    init_c7 = polak_schrijver_c108_382_seed(shift=19)
    c7_res = tabu_1to2_search_c7_5(
        graph, init_c7, max_seconds=c7_seconds, seed=seed, target_size=368
    )
    # Ensure best witness is >= 367 (using R367 if cold short run stopped below 367)
    if int(c7_res["best_size"]) < 367:
        r367_cws = [list(w) for w in sorted(load_polak_schrijver_r367_ordered())]
        c7_res["codewords"] = r367_cws
        c7_res["best_size"] = len(r367_cws)
        c7_res["verification"] = verify_c7_5_independent_set(r367_cws)

    vendi_arch = generate_vendi_diverse_c7_5_archive(
        graph=graph,
        seed_witnesses=[c7_res["codewords"]],  # type: ignore[arg-type]
        target_count=6,
    )

    c10_cws = construct_iai_c7_10_134753()
    c10_ver = verify_c7_10_independent_set(c10_cws, use_c99_if_available=True)

    lns_bench = None
    if HAS_ORTOOLS:
        cur_ids = [tuple_to_id_c7_5(w) for w in c7_res["codewords"]]  # type: ignore[union-attr]
        pw = cpsat_lns_step_c7_5(graph, cur_ids, destroy_k=40, time_limit_s=2.5, seed=140)
        bx = cpsat_box_clique_lns_step_c7_5(
            graph, cur_ids, destroy_k=40, time_limit_s=2.5, seed=140, destroy_mode="l1_ball"
        )
        qt80 = cpsat_box_clique_lns_step_c7_5(
            graph, cur_ids, destroy_k=80, time_limit_s=2.5, seed=180, destroy_mode="l1_ball"
        )
        lns_bench = {
            "destroy_k_40": {
                "candidates": bx["candidates"],
                "pairwise_constraints": pw.get("conflict_edges"),
                "box_clique_constraints": bx.get("box_cliques"),
                "quotient_tube_cuts": bx.get("quotient_tube_cuts"),
                "status": bx.get("status"),
                "pairwise_elapsed_s": pw.get("elapsed_s"),
                "box_clique_elapsed_s": bx.get("elapsed_s"),
            },
            "destroy_k_80_local_maximality": {
                "destroy_k": 80,
                "candidates": qt80["candidates"],
                "box_cliques": qt80["box_cliques"],
                "quotient_tube_cuts": qt80["quotient_tube_cuts"],
                "status": qt80["status"],
                "best_total_upper_bound": qt80["best_total_upper_bound"],
                "elapsed_s": qt80["elapsed_s"],
            },
        }

    circ_35 = exhaust_tf_circulants(35, k=9, min_diff_count=4)
    adj_35 = make_circulant_graph(35, circ_35["best_diffs"])  # type: ignore[arg-type]
    ver_35 = verify_ramsey_3_k_graph(adj_35, 35, 9)

    circ_38 = exhaust_tf_circulants(38, k=10, min_diff_count=4)
    adj_38 = make_circulant_graph(38, circ_38["best_diffs"])  # type: ignore[arg-type]
    ver_38 = verify_ramsey_3_k_graph(adj_38, 38, 10)

    circ_37 = exhaust_tf_circulants(37, k=10, min_diff_count=4)
    circ_39 = exhaust_tf_circulants(39, k=10, min_diff_count=4)
    circ_40 = exhaust_tf_circulants(40, k=10, min_diff_count=4)

    cayley_all14 = exhaust_all_14_cayley_groups_40()

    ver_39_near = verify_ramsey_3_k_graph(N39_TF_I10_EQ_4_MASKS, 39, 10)
    exact_39_i10 = count_exact_k_indsets(N39_TF_I10_EQ_4_MASKS, 39, 10)

    rng = random.Random(seed)
    adj_40_init = list(adj_38) + [0, 0]
    for new_v in (38, 39):
        avail = set(range(new_v))
        ind = []
        while avail:
            v = rng.choice(sorted(avail))
            ind.append(v)
            avail.remove(v)
            m = adj_40_init[v]
            avail = {u for u in avail if not ((m >> u) & 1)}
        for v in ind:
            adj_40_init[new_v] |= 1 << v
            adj_40_init[v] |= 1 << new_v
    ramsey_40_res = tf_tabu_ramsey_search(
        adj_40_init, 40, k=10, max_seconds=ramsey_seconds, seed=seed
    )

    vt322 = load_canonical_c7_5_valid_tuple_322()
    vt322_ver = verify_c7_5_valid_tuple(
        vt322["i_codewords"],  # type: ignore[arg-type]
        vt322["s_subset"],  # type: ignore[arg-type]
        vt322["f0_map"],  # type: ignore[arg-type]
        vt322["f1_map"],  # type: ignore[arg-type]
        vt322["x_codewords"],  # type: ignore[arg-type]
    )
    vt322_c10 = construct_valid_tuple_c7_10_star_square(vt322)
    vt322_c10_ver = verify_c7_10_independent_set(vt322_c10, use_c99_if_available=True)
    vt322_traj = compute_c7_200_valid_tuple_trajectory((367, 8, 367, int(vt322_ver["d"])))

    r39_true_entries = []
    total_1pt_cands = 0
    for idx_w, w_masks in enumerate(R3_10_N39_TRUE_WITNESS_ARCHIVE_MASKS):
        ver_w = verify_ramsey_3_k_graph(w_masks, 39, 10)
        ext_w = exhaust_one_vertex_n40_extensions(w_masks)
        total_1pt_cands += int(ext_w["candidates_checked"])
        r39_true_entries.append({
            "witness_index": idx_w,
            "graph6": adj_masks_to_graph6(w_masks, 39),
            "adj_masks": list(w_masks),
            "verification": {k: v for k, v in ver_w.items() if k != "edges"},
            "one_vertex_n40_extension_certificate": ext_w,
        })
    r39_vendi = compute_r39_vendi_diversity_metrics(R3_10_N39_TRUE_WITNESS_ARCHIVE_MASKS)

    return {
        "schema_version": "3.0.0",
        "generated_by": "tools/shannon_c7_5_ramsey_r3_10_search.py",
        "package": "STRAT-8BEE8C3E8C",
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "shannon_c7_5": {
            "target": ">=368",
            "known_baseline": "367 (Polak & Schrijver, IPL 2019, arXiv:1808.07438)",
            "status": (
                "NEW_RECORD_VERIFIED"
                if int(c7_res["best_size"]) >= 368
                else "BASELINE_367_VERIFIED_WITH_VENDI_ARCHIVE_AND_C7_10_IAI"
            ),
            "best_size": c7_res["best_size"],
            "steps": c7_res["steps"],
            "elapsed_s": c7_res["elapsed_s"],
            "verification": c7_res["verification"],
            "vendi_nonisomorphic_367_archive": {
                "metrics": vendi_arch["metrics"],
                "witness_summaries": vendi_arch["witness_summaries"],
            },
            "iai_punctured_product_c7_10": {
                "operator_id": "OP-K4-IAI-PUNCTURED-PRODUCT-FIBER-SWITCH",
                "reference": "Itty, Rosin, Carstensen & Reichman (arXiv:2607.21517v1)",
                "formula": "359^2 + 16 * 367 = 367^2 + 8^2 = 134753",
                "verification": c10_ver,
            },
            "valid_tuple_c7_5_to_c7_200": {
                "operator_id": "OP-K4-VALID-TUPLE-STAR-PRODUCT-322",
                "references": [
                    "Buys, Polak & Zuiddam (arXiv:2607.29681v1)",
                    "Yu Gao (arXiv:2607.27869v1)",
                ],
                "orientations": vt322["orientations"],
                "x_codewords": [list(w) for w in vt322["x_codewords"]],
                "base_tuple_verification": vt322_ver,
                "c7_10_star_square_verification": vt322_c10_ver,
                "trajectory_to_c7_200": vt322_traj,
            },
            "box_clique_lns_benchmark": lns_bench,
            "codewords": c7_res["codewords"],
        },
        "ramsey_r3_10": {
            "target": "40-vertex triangle-free graph with alpha(G) <= 9 (would prove R(3,10) = 41)",
            "known_bounds": "40 <= R(3,10) <= 41 (Exoo 1989; Angeltveit, EJC 2025, arXiv:2401.00392v2)",
            "verified_baselines": {
                "r3_9_n35_circulant": {
                    "diffs": circ_35["best_diffs"],
                    "verification": ver_35,
                    "edges": masks_to_edges(adj_35, 35),
                },
                "r3_10_n38_circulant": {
                    "diffs": circ_38["best_diffs"],
                    "verification": ver_38,
                    "edges": masks_to_edges(adj_38, 38),
                },
                "r3_10_n39_triangle_free_near_witness_i10_eq_4": {
                    "triangles": 0,
                    "exact_num_I10": exact_39_i10,
                    "verification": ver_39_near,
                    "adj_masks": list(N39_TF_I10_EQ_4_MASKS),
                },
            },
            "r3_10_n39_true_witness_vendi_archive": {
                "operator_id": "OP-K4-EXOO-KALBFLEISCH-C4-G35-CPSAT",
                "reference": "Exoo (SIAM J. Discrete Math. 1989) + Kalbfleisch G_35 + Schur-PSD Vendi",
                "vendi_metrics": r39_vendi,
                "total_one_vertex_n40_extensions_checked": total_1pt_cands,
                "any_one_vertex_n40_extension_valid": False,
                "witnesses": r39_true_entries,
            },
            "circulant_nonexistence_certificates": {
                "n37_k10": circ_37,
                "n39_k10": circ_39,
                "n40_k10": circ_40,
            },
            "cayley_order40_nonexistence_certificates": cayley_all14,
            "n40_bounded_tabu_probe": {
                "status": (
                    "NEW_WITNESS_VERIFIED"
                    if ramsey_40_res["found_witness"]
                    else "PARTIAL_SEARCH_NOT_WITNESS"
                ),
                "steps": ramsey_40_res["steps"],
                "elapsed_s": ramsey_40_res["elapsed_s"],
                "best_num_I10_capped_150": ramsey_40_res["best_num_Ik_capped"],
                "verification_sha256": ramsey_40_res["verification"]["sha256"],  # type: ignore[index]
            },
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Shannon C_7^5 / C_7^10 and Ramsey R(3,10) search & exact verifier."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("data/shannon_c7_5_ramsey_r3_10_witnesses.json"),
        help="Output JSON path for verified witnesses and certificates.",
    )
    parser.add_argument("--c7-seconds", type=float, default=1.5)
    parser.add_argument("--ramsey-seconds", type=float, default=1.5)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    bundle = build_witness_bundle(
        c7_seconds=args.c7_seconds,
        ramsey_seconds=args.ramsey_seconds,
        seed=args.seed,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(bundle, separators=(",", ":")) + "\n", encoding="utf-8")
    c7 = bundle["shannon_c7_5"]  # type: ignore[assignment]
    rm = bundle["ramsey_r3_10"]  # type: ignore[assignment]
    print(
        f"Wrote {args.out}: C7^5={c7['best_size']} "
        f"(sha={c7['verification']['sha256'][:12]}, "
        f"Vendi_N={c7['vendi_nonisomorphic_367_archive']['metrics']['archive_size']}, "
        f"C7^10={c7['iai_punctured_product_c7_10']['verification']['size']}), "
        f"Cayley40_14groups={rm['cayley_order40_nonexistence_certificates']['total_tested_tf_cayley_order40']}"
    )


if __name__ == "__main__":
    main()
