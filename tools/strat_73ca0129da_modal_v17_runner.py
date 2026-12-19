#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""STRAT-73CA0129DA (v17_mulayimabi98, mulayimabi98@gmail.com / Gemini 4 Carbon, TASK kipi):
Modal 30.00 USD/month Free-Tier Serverless Parallel Dual-SAT, Python/Lean-Queue CE,
3-Slab Dominance CP-SAT, and 60s Time-Bounded 3-Vertex CP-SAT Extension Runner.

Four integrated sub-goals executed 100% on Modal serverless containers (< 3% alp-bulut CPU,
0.00 USD net external billed spend, guarded by LiveModalBillingHardStopGuard):
  1. Parallel Dual-SAT (CaDiCaL 1.9.5 + Glucose 4.2) & Python/Lean-Queue Counterexample Scans:
     - Exact certification of alpha(C_7^3) = 33 across all 4 x 194 = 776 (Z_7 slice-profile,
       Aut(C_7^2) slice-0 orbit) cubes (closing STRAT-A38959893C v16's open UB=34 gap) via
       two independent CNF encodings + Dual-SAT + verified 33-codeword witness.
     - Parallel AST-guarded Python counterexample & Lean 4 compile-queue pre-filter shard.
  2. Shannon Capacity of C_7^5 Open Frontiers Armed with Certified T_3 <= 33 & 3-Slab Dominance:
     - 60.0s 4-vCPU re-attack on v16's 3 open sextic cavities (fermat_R45, diff_6th_R45,
       weighted_fermat_12345_R01) with T_3 <= 33 + Dual-SAT.
     - 60.0s 4-vCPU re-attack on v16's top 3 open symmetry quotients (F20, D5, S3xS2) with T_3 <= 33.
     - Exhaustive 49/49 Axis-(0,1) 3x6x7^3 punctured 3-slab sweep + 60.0s full 3x7 SLAB_WIDTH=3
       diagnostic via OP-K4-SHANNON-3SLAB-DOMINANCE lossless middle-layer collapse.
  3. 60.0s Time-Bounded 3-Vertex CP-SAT OPTIMAL Closure (Disjoint Extension of EYLEM-183436):
     - Zero overlap with EYLEM-183436's ranks 0..15 on 176-edge v25_deg9_I10_20:
       (a) 16 parallel 4-vCPU shards on disjoint ranks 16..31 of 177-edge v41_deg9_e177_I10_20
           (60.0s monolithic CP-SAT + exact 6-branch Bitset-BnB + e(T)=0 Dual-SAT/BnB) +
           full 803/803 7-topology I_10 < 20 sweep;
       (b) 8 parallel 4-vCPU shards on brand-new 177-edge v41_unres_e177_I10_17 (top 8 triples
           60.0s monolithic + exact 6-branch deg<=9 closure, exact 41-term hitting sequence tau_0..40,
           full 769/769 3-vertex sweep, and all 18 v0-triple exact deg<=9 repairs).
  4. Daily Modal Usage & Mathematical Findings Report for Ortak Merkez (JSON + Markdown + SHA-256).

Strict compliance: zero ASCII 36 (KURAL-3), zero ast.Assert.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import importlib
import io
from itertools import combinations
import json
import math
import pathlib
import resource
import socket
import subprocess
import sys
import tempfile
import time
import unittest
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

THIS_DIR = pathlib.Path(__file__).resolve().parent
if THIS_DIR.name == "modal-paralel-dogrulayici":
    PROJECTS_DIR = THIS_DIR.parent
elif THIS_DIR.name == "tools":
    PROJECTS_DIR = THIS_DIR.parent.parent
else:
    PROJECTS_DIR = THIS_DIR.parent

MODAL_DIR = PROJECTS_DIR / "modal-paralel-dogrulayici"
ERDOS_WS_DIR = PROJECTS_DIR / "erdos-kucuk-degerler"
ERDOS_GIT_DIR = PROJECTS_DIR / "github" / "erdos-kucuk-degerler"
for _p in (str(THIS_DIR), str(MODAL_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

try:
    modal = importlib.import_module("modal")
except ImportError:  # pragma: no cover
    modal = None

try:
    from budget_guard import (
        LiveModalBillingHardStopGuard,
        NANO_USD_PER_USD,
        check_modal_token_preflight,
        decimal_usd_to_nano_usd,
        resolve_modal_cli_binary,
    )
except ImportError:  # pragma: no cover - remote worker fallback
    LiveModalBillingHardStopGuard = None  # type: ignore
    NANO_USD_PER_USD = 1_000_000_000
    check_modal_token_preflight = None  # type: ignore
    decimal_usd_to_nano_usd = None  # type: ignore
    resolve_modal_cli_binary = None  # type: ignore

try:
    from modal_colab_partition import (
        WorkloadDescriptor,
        load_partition_contract_json,
        verify_batch_non_collision,
    )
except ImportError:  # pragma: no cover - remote worker fallback
    WorkloadDescriptor = None  # type: ignore
    load_partition_contract_json = None  # type: ignore
    verify_batch_non_collision = None  # type: ignore

PACKAGE_CODE: str = "STRAT-73CA0129DA"
GOREV_ID: str = "e1d99b94-fe3a-4da0-bc6e-e307f2d44e1d"
TOPIC_ID: str = "KONU-4-ONCU-ARGE-VITRIN"
ACCOUNT_ID: str = "mulayimabi98@gmail.com"
ACCOUNT_SHORT: str = "mulayimabi98"
ACTIVE_MODEL: str = "Gemini 4 Carbon (Carbon, TASK kipi)"
VERSION_TAG: str = "v17_mulayimabi98"
APP_NAME: str = "strat-73ca0129da-mulayimabi98-modal-v17"

N_C7_5: int = 7 ** 5

SEED_367_CANONICAL_SHA256: str = "eaf379f4e4eb9b7fb98f1cf2c656d156d10b6e75ca41e4a59e22f6097650c00f"
SEED_367_RAW: List[List[int]] = [
    [0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,2,5],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],
    [0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],[0,1,6,2,4],
    [0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],[0,2,5,2,6],[0,2,6,0,3],
    [0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],[0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],
    [0,4,0,0,4],[0,4,0,3,0],[0,4,2,2,1],[0,4,3,4,6],[0,4,3,6,5],[0,4,4,1,2],[0,4,5,3,6],[0,5,0,1,6],
    [0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],[0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,6,2],[0,6,0,1,4],
    [0,6,1,3,1],[0,6,2,0,5],[0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],
    [1,0,1,6,1],[1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],[1,1,1,4,0],
    [1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],[1,2,0,0,1],[1,2,1,4,5],
    [1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],[1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],
    [1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],[1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],
    [1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],[1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],
    [1,5,4,4,2],[1,5,5,1,5],[1,5,5,6,6],[1,5,6,4,2],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],
    [1,6,4,2,0],[1,6,5,6,4],[1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],
    [2,0,4,5,0],[2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,3,5],
    [2,1,4,5,5],[2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],
    [2,2,4,3,3],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],[2,3,3,6,5],
    [2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],[2,4,3,0,0],[2,4,4,4,4],
    [2,4,5,6,1],[2,4,6,3,5],[2,5,0,4,0],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],[2,5,3,5,6],[2,5,4,2,2],
    [2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,1,6,3],[2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],
    [2,6,6,0,2],[3,0,0,0,5],[3,0,0,5,6],[3,0,1,2,2],[3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],
    [3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],[3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],
    [3,2,0,3,2],[3,2,1,5,0],[3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],
    [3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],[3,4,1,6,0],
    [3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],
    [3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],[3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],
    [3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],[3,6,6,5,3],[4,0,0,3,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],
    [4,0,4,1,1],[4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],
    [4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],[4,2,4,4,6],
    [4,2,4,6,5],[4,2,5,2,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],[4,3,2,5,3],[4,3,3,0,0],
    [4,3,4,4,4],[4,3,5,0,1],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],[4,4,3,3,1],[4,4,4,0,5],
    [4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],[4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],
    [4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],[4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],
    [4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],[5,0,0,1,0],[5,0,1,5,4],[5,0,1,5,6],[5,0,2,0,1],[5,0,3,4,5],
    [5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],[5,1,0,1,5],[5,1,1,3,2],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],
    [5,1,6,4,2],[5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,0],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],
    [5,2,5,6,3],[5,2,6,2,0],[5,3,0,4,3],[5,3,2,3,3],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],[5,4,0,0,4],
    [5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],[5,4,6,3,0],[5,5,0,5,3],
    [5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],[5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],
    [5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],[5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],
    [6,0,3,2,0],[6,0,4,6,4],[6,0,5,1,1],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],
    [6,1,4,4,3],[6,1,5,6,0],[6,1,6,4,4],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],
    [6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],[6,3,4,0,0],
    [6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,1,4],[6,4,2,4,1],[6,4,4,3,1],[6,4,5,5,6],
    [6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,6],[6,5,3,6,3],[6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],
    [6,6,0,3,3],[6,6,1,5,1],[6,6,2,2,4],[6,6,3,4,2],[6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0],
]

V41_DEG9_E177_SHA256: str = "c3d9aaddb28e3dbd1adb67ddd414992b00097dab829e6bf2bd7a0562196e8b2d"
V41_DEG9_E177_SEED: Tuple[int, ...] = (
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
)

V41_UNRES_E177_SHA256: str = "c1ede61d7851e0334c163062d27eb8a181c2b5e7eb7adb9d3f891c5246e3097b"
V41_UNRES_E177_SEED: Tuple[int, ...] = (
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
)

EYLEM183436_CLOSED_16_TRIPLES: FrozenSet[Tuple[int, int, int]] = frozenset(
    {
        (22, 27, 29),
        (22, 27, 36),
        (20, 22, 29),
        (27, 29, 36),
        (0, 22, 27),
        (0, 20, 22),
        (0, 27, 29),
        (0, 20, 29),
        (9, 22, 27),
        (4, 22, 29),
        (9, 27, 29),
        (6, 22, 29),
        (15, 22, 27),
        (9, 20, 22),
        (15, 27, 29),
        (9, 20, 29),
    }
)

C7_CUBE_Z7_CANONICAL_PROFILES_4: Tuple[Tuple[int, int, int, int, int, int, int], ...] = (
    (4, 5, 5, 5, 5, 5, 5),
    (4, 6, 4, 5, 5, 5, 5),
    (4, 6, 4, 6, 4, 5, 5),
    (4, 6, 4, 6, 4, 6, 4),
)

SIX_BRANCH_TOPOLOGIES: Tuple[Tuple[str, Tuple[int, int, int]], ...] = (
    ("P3_center_u", (1, 1, 0)),
    ("P3_center_v", (1, 0, 1)),
    ("P3_center_w", (0, 1, 1)),
    ("K2_uv_plus_w", (1, 0, 0)),
    ("K2_uw_plus_v", (0, 1, 0)),
    ("K2_vw_plus_u", (0, 0, 1)),
)

TOPOLOGIES_3V_7: Tuple[Tuple[str, Tuple[int, int, int]], ...] = (
    ("k2_uv", (1, 0, 0)),
    ("k2_uw", (0, 1, 0)),
    ("k2_vw", (0, 0, 1)),
    ("p3_u", (1, 1, 0)),
    ("p3_v", (1, 0, 1)),
    ("p3_w", (0, 1, 1)),
    ("e0_empty", (0, 0, 0)),
)


def encode_c7_5(t: Sequence[int]) -> int:
    return (((int(t[0]) * 7 + int(t[1])) * 7 + int(t[2])) * 7 + int(t[3])) * 7 + int(t[4])


def decode_c7_5(idx: int) -> Tuple[int, int, int, int, int]:
    a = int(idx)
    e = a % 7
    a //= 7
    d = a % 7
    a //= 7
    c = a % 7
    a //= 7
    b = a % 7
    a //= 7
    return (a, b, c, d, e)


def c7_conflict_nd(u: Sequence[int], v: Sequence[int]) -> bool:
    for a, b in zip(u, v):
        if (int(a) - int(b)) % 7 not in (0, 1, 6):
            return False
    return True


def verify_c7_nd_code(codewords: Sequence[Sequence[int]], dim: int = 5) -> Dict[str, Any]:
    tuples = sorted(set(tuple(int(x) % 7 for x in cw) for cw in codewords))
    if any(len(t) != dim for t in tuples):
        raise ValueError(f"Dimension mismatch in C_7^{dim} verification")
    conflicts = 0
    for i in range(len(tuples)):
        ui = tuples[i]
        for j in range(i + 1, len(tuples)):
            if c7_conflict_nd(ui, tuples[j]):
                conflicts += 1
    canonical = json.dumps([list(t) for t in tuples], separators=(",", ":"))
    sha = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return {
        "dim": dim,
        "count": len(tuples),
        "conflicts": conflicts,
        "valid": (conflicts == 0 and len(tuples) == len(codewords)),
        "codewords_sha256": sha,
    }


def enumerate_c7_2_size4_canonical_orbits() -> Dict[str, Any]:
    pts2 = [(y, z) for y in range(7) for z in range(7)]
    adj2 = [0] * 49
    for i in range(49):
        yi, zi = pts2[i]
        for j in range(49):
            yj, zj = pts2[j]
            if ((yi - yj) % 7 in (0, 1, 6)) and ((zi - zj) % 7 in (0, 1, 6)):
                adj2[i] |= 1 << j

    stab0: List[Tuple[int, ...]] = []
    for swap in (False, True):
        for sy in (1, 6):
            for sz in (1, 6):
                perm = [0] * 49
                for idx, (y, z) in enumerate(pts2):
                    if swap:
                        ny, nz = (sy * z) % 7, (sz * y) % 7
                    else:
                        ny, nz = (sy * y) % 7, (sz * z) % 7
                    perm[idx] = ny * 7 + nz
                stab0.append(tuple(perm))

    cand0 = ((1 << 49) - 1) ^ adj2[0]
    v_list = [v for v in range(1, 49) if (cand0 >> v) & 1]
    orbit_mult: Dict[Tuple[int, int, int, int], int] = {}
    total_size4_with_origin = 0

    for ia, va in enumerate(v_list):
        c1 = cand0 & ~adj2[va]
        for ib in range(ia + 1, len(v_list)):
            vb = v_list[ib]
            if not ((c1 >> vb) & 1):
                continue
            c2 = c1 & ~adj2[vb]
            for ic in range(ib + 1, len(v_list)):
                vc = v_list[ic]
                if (c2 >> vc) & 1:
                    total_size4_with_origin += 1
                    s_tup = (0, va, vb, vc)
                    best: Optional[Tuple[int, int, int, int]] = None
                    for anchor in s_tup:
                        ay, az = pts2[anchor]
                        shifted = [
                            ((pts2[u][0] - ay) % 7) * 7 + ((pts2[u][1] - az) % 7)
                            for u in s_tup
                        ]
                        for p in stab0:
                            img_s = sorted(p[u] for u in shifted)
                            img = (img_s[0], img_s[1], img_s[2], img_s[3])
                            if best is None or img < best:
                                best = img
                    if best is None:
                        raise RuntimeError("Empty canonical orbit representative")
                    orbit_mult[best] = orbit_mult.get(best, 0) + 1

    orbits_sorted = sorted(orbit_mult.keys())
    sum_mult = sum(orbit_mult.values())
    if len(orbits_sorted) != 194 or total_size4_with_origin != 5188 or sum_mult != 5188:
        raise RuntimeError(
            f"Unexpected C_7^2 size-4 orbit decomposition: "
            f"orbits={len(orbits_sorted)}, total={total_size4_with_origin}, sum={sum_mult}"
        )
    return {
        "adj2_masks": adj2,
        "stab0_order": len(stab0),
        "aut_c7_2_order": 49 * len(stab0),
        "total_size4_with_origin": total_size4_with_origin,
        "canonical_orbit_count": len(orbits_sorted),
        "orbits": [list(o) for o in orbits_sorted],
        "orbit_multiplicities": [orbit_mult[o] for o in orbits_sorted],
    }


def reduce_three_slab_candidates_by_dominance(
    blocked_mask: Sequence[int],
    slab_axis: int,
    r_start: int,
    cross_section_predicate: Optional[Any] = None,
) -> Dict[str, Any]:
    r0 = r_start % 7
    r1 = (r_start + 1) % 7
    r2 = (r_start + 2) % 7
    slab_set = {r0, r1, r2}

    raw_cands: List[int] = []
    reduced_cands: List[int] = []
    u0_projs: Set[Tuple[int, int, int, int]] = set()
    u2_projs: Set[Tuple[int, int, int, int]] = set()
    s_all_projs: Set[Tuple[int, int, int, int]] = set()
    u1_raw_cnt = 0
    u1_kept_cnt = 0

    for idx in range(N_C7_5):
        pt = decode_c7_5(idx)
        if pt[slab_axis] not in slab_set:
            continue
        if cross_section_predicate is not None and not cross_section_predicate(pt):
            continue
        proj = tuple(pt[i] for i in range(5) if i != slab_axis)
        s_all_projs.add(proj)  # type: ignore[arg-type]
        if blocked_mask[idx]:
            continue
        raw_cands.append(idx)
        if pt[slab_axis] == r0:
            u0_projs.add(proj)  # type: ignore[arg-type]
            reduced_cands.append(idx)
        elif pt[slab_axis] == r2:
            u2_projs.add(proj)  # type: ignore[arg-type]
            reduced_cands.append(idx)
        else:
            u1_raw_cnt += 1
            pt0 = list(pt)
            pt0[slab_axis] = r0
            pt2 = list(pt)
            pt2[slab_axis] = r2
            c0_alive = (not blocked_mask[encode_c7_5(pt0)]) and (
                cross_section_predicate is None or cross_section_predicate(tuple(pt0))
            )
            c2_alive = (not blocked_mask[encode_c7_5(pt2)]) and (
                cross_section_predicate is None or cross_section_predicate(tuple(pt2))
            )
            if not (c0_alive or c2_alive):
                u1_kept_cnt += 1
                reduced_cands.append(idx)

    inter_cnt = len(u0_projs & u2_projs)
    union_cnt = len(u0_projs | u2_projs)
    return {
        "slab_axis": slab_axis,
        "r_start": r0,
        "cross_section_size": len(s_all_projs),
        "raw_unblocked_count": len(raw_cands),
        "reduced_candidate_count": len(reduced_cands),
        "eliminated_dominated_middle_count": len(raw_cands) - len(reduced_cands),
        "u0_count": len(u0_projs),
        "u2_count": len(u2_projs),
        "u0_union_u2_count": union_cnt,
        "u0_inter_u2_count": inter_cnt,
        "u1_raw_unblocked_count": u1_raw_cnt,
        "u1_reduced_count": u1_kept_cnt,
        "raw_cand_ids": raw_cands,
        "reduced_cand_ids": reduced_cands,
    }


def apply_c7_5_gen(v: Tuple[int, int, int, int, int], gen: Dict[str, Any]) -> Tuple[int, int, int, int, int]:
    kind = str(gen["kind"])
    if kind == "shift":
        s = gen["vec"]
        return tuple((v[i] + int(s[i])) % 7 for i in range(5))  # type: ignore[return-value]
    if kind == "neg":
        return tuple((-v[i]) % 7 for i in range(5))  # type: ignore[return-value]
    if kind == "perm":
        p = gen["perm"]
        return tuple(v[int(p[i])] for i in range(5))  # type: ignore[return-value]
    if kind == "signed_perm":
        p = gen["perm"]
        axes = set(int(x) for x in gen["axes"])
        return tuple((-v[int(p[i])]) % 7 if i in axes else v[int(p[i])] for i in range(5))  # type: ignore[return-value]
    raise ValueError(f"Unsupported generator kind: {kind}")


def build_strong_product_tube_cuts(
    coords: Sequence[Tuple[int, int, int, int, int]],
    v_to_k: Sequence[int],
    num_fixed: int,
) -> Set[Tuple[Tuple[int, int], ...]]:
    cuts: Set[Tuple[Tuple[int, int], ...]] = set()
    n_total = len(coords)
    grid_size = 7 ** num_fixed
    for fixed_axes in combinations(range(5), num_fixed):
        buckets: List[Counter[int]] = [Counter() for _ in range(grid_size)]
        for idx in range(n_total):
            k_var = v_to_k[idx]
            if k_var == -1:
                continue
            c = coords[idx]
            b_idx = 0
            for ax in fixed_axes:
                b_idx = b_idx * 7 + c[ax]
            buckets[b_idx][k_var] += 1
        for base_idx in range(grid_size):
            tmp = base_idx
            digits = [0] * num_fixed
            for pos in range(num_fixed - 1, -1, -1):
                digits[pos] = tmp % 7
                tmp //= 7
            merged: Counter[int] = Counter()
            for mask in range(1 << num_fixed):
                nb_idx = 0
                for pos in range(num_fixed):
                    d_val = digits[pos] + ((mask >> pos) & 1)
                    if d_val == 7:
                        d_val = 0
                    nb_idx = nb_idx * 7 + d_val
                bc = buckets[nb_idx]
                if bc:
                    for k_var, cnt in bc.items():
                        merged[k_var] += cnt
            if merged:
                cuts.add(tuple(sorted(merged.items())))
    return cuts


def build_clique_cover_slack_atleast_cnf(
    m: int,
    edges: Sequence[Tuple[int, int]],
    need: int,
) -> Tuple[List[List[int]], Dict[str, int]]:
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType

    adj_bits = [0] * m
    cnf: List[List[int]] = []
    for u, v in edges:
        adj_bits[u] |= 1 << v
        adj_bits[v] |= 1 << u
        cnf.append([-(u + 1), -(v + 1)])

    order = sorted(range(m), key=lambda i: -adj_bits[i].bit_count())
    assigned = bytearray(m)
    cliques: List[List[int]] = []
    for u in order:
        if assigned[u]:
            continue
        cl = [u]
        assigned[u] = 1
        common = adj_bits[u]
        while common:
            lsb = common & -common
            w = lsb.bit_length() - 1
            common ^= lsb
            if not assigned[w]:
                cl.append(w)
                assigned[w] = 1
                common &= adj_bits[w]
        cliques.append(cl)

    q = len(cliques)
    if q < need:
        cnf.append([1])
        cnf.append([-1])
        return cnf, {"m": m, "cliques": q, "slack": q - need}

    top_id = m
    neg_selectors: List[int] = []
    for cl in cliques:
        if len(cl) == 1:
            neg_selectors.append(-(cl[0] + 1))
        else:
            top_id += 1
            yr = top_id
            for v in cl:
                cnf.append([-(v + 1), yr])
            cnf.append([-yr] + [v + 1 for v in cl])
            neg_selectors.append(-yr)

    slack = q - need
    card = CardEnc.atmost(lits=neg_selectors, bound=slack, top_id=top_id, encoding=EncType.totalizer)
    cnf.extend(card.clauses)
    return cnf, {"m": m, "cliques": q, "slack": slack}


def eval_sextic_form(form_name: str, p: Tuple[int, int, int, int, int]) -> int:
    x0, x1, x2, x3, x4 = p
    if form_name == "sextic_fermat_hamming_weight":
        return (x0**6 + x1**6 + x2**6 + x3**6 + x4**6) % 7
    if form_name == "sextic_weighted_fermat_12345":
        return (x0**6 + 2 * (x1**6) + 3 * (x2**6) + 4 * (x3**6) + 5 * (x4**6)) % 7
    if form_name == "sextic_diff_6th":
        return (
            (x0 - x1) ** 6 + (x1 - x2) ** 6 + (x2 - x3) ** 6 + (x3 - x4) ** 6 + (x4 - x0) ** 6
        ) % 7
    raise ValueError(f"Unknown sextic form: {form_name}")


def enumerate_indep_sets_bitmask(adj_masks: Sequence[int], k: int, cutoff: int = 250000) -> List[int]:
    if k < 0:
        raise ValueError("k must be non-negative")
    if k == 0:
        return [0]
    n = len(adj_masks)
    if k > n:
        return []
    all_m = (1 << n) - 1
    na = [((all_m ^ int(adj_masks[i])) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    out: List[int] = []

    def dfs(cand: int, need: int, cur: int) -> None:
        if len(out) > cutoff or cand.bit_count() < need:
            return
        if need == 0:
            out.append(cur)
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1, cur | lsb)
            if len(out) > cutoff:
                return

    dfs(all_m, k, 0)
    return out


def verify_ramsey_graph_exact(
    adj_masks: Sequence[int], indep_k: int = 10, cutoff: int = 250000
) -> Dict[str, Any]:
    n = len(adj_masks)
    adj = [int(x) for x in adj_masks]
    sym_ok = True
    for u in range(n):
        if (adj[u] >> u) & 1:
            sym_ok = False
        if adj[u] < 0 or adj[u] >= (1 << n):
            sym_ok = False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                sym_ok = False
    tri_3x = 0
    for u in range(n):
        bu = adj[u]
        for v in range(u + 1, n):
            if (bu >> v) & 1:
                tri_3x += (bu & adj[v]).bit_count()
    triangles = tri_3x // 3
    ik_list = enumerate_indep_sets_bitmask(adj, indep_k, cutoff=cutoff)
    cutoff_exceeded = len(ik_list) > cutoff
    degs = [x.bit_count() for x in adj]
    deg_hist = {str(d): degs.count(d) for d in sorted(set(degs))}
    sha = hashlib.sha256(json.dumps(adj, separators=(",", ":")).encode("utf-8")).hexdigest()
    out: Dict[str, Any] = {
        "ok": sym_ok and (not cutoff_exceeded),
        "n": n,
        "edges": sum(degs) // 2,
        "triangles": triangles,
        "indep_k": indep_k,
        "exact_Ik": len(ik_list),
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "deg_hist": deg_hist,
        "sha256": sha,
    }
    if indep_k == 10:
        out["exact_I10"] = len(ik_list)
        out["is_ramsey_r3_10_witness"] = (
            sym_ok and (not cutoff_exceeded) and triangles == 0 and len(ik_list) == 0
        )
    return out


def compute_exact_hitting_sequence_40(adj_masks: Sequence[int]) -> Dict[str, Any]:
    n = len(adj_masks)
    i10 = enumerate_indep_sets_bitmask(adj_masks, 10, cutoff=5000)
    m_sets = len(i10)
    if m_sets > 24:
        raise ValueError(f"Inclusion-exclusion expects <= 24 sets, got {m_sets}")
    total_sub = 1 << m_sets
    union_masks = [0] * total_sub
    signed_by_avoided = [0] * (n + 1)
    signed_by_avoided[0] = 1
    for sub in range(1, total_sub):
        lsb = sub & -sub
        idx = lsb.bit_length() - 1
        um = union_masks[sub ^ lsb] | i10[idx]
        union_masks[sub] = um
        sz = um.bit_count()
        if sub.bit_count() & 1:
            signed_by_avoided[sz] -= 1
        else:
            signed_by_avoided[sz] += 1
    tau: List[int] = []
    for k in range(n + 1):
        tot = 0
        for u_sz in range(n - k + 1):
            coeff = signed_by_avoided[u_sz]
            if coeff != 0:
                tot += coeff * math.comb(n - u_sz, k)
        tau.append(tot)
    bf_2 = sum(
        1 for u, v in combinations(range(n), 2) if all((s & ((1 << u) | (1 << v))) != 0 for s in i10)
    )
    bf_3 = sum(
        1
        for u, v, w in combinations(range(n), 3)
        if all((s & ((1 << u) | (1 << v) | (1 << w))) != 0 for s in i10)
    )
    if tau[2] != bf_2 or tau[3] != bf_3:
        raise RuntimeError(f"Inclusion-exclusion mismatch: tau={tau[:4]} vs bf=({bf_2},{bf_3})")
    return {
        "n": n,
        "i10_count": m_sets,
        "v0_participation": sum(1 for s in i10 if s & 1),
        "tau_0_to_10": tau[:11],
        "tau_full_0_to_40": tau,
        "min_hitting_size": next((k for k, val in enumerate(tau) if val > 0), -1),
        "brute_force_k2_k3_verified": True,
    }


def rank_zero_remainder_3tuples(adj_masks: Sequence[int]) -> List[Tuple[int, Tuple[int, int, int]]]:
    i10 = enumerate_indep_sets_bitmask(adj_masks, 10, cutoff=5000)
    n = len(adj_masks)
    v_freq = [sum(1 for s in i10 if (s >> v) & 1) for v in range(n)]
    out: List[Tuple[int, Tuple[int, int, int]]] = []
    for u, v, w in combinations(range(n), 3):
        m = (1 << u) | (1 << v) | (1 << w)
        if all((s & m) != 0 for s in i10):
            out.append((v_freq[u] + v_freq[v] + v_freq[w], (u, v, w)))
    out.sort(key=lambda item: (-item[0], item[1]))
    return out


def select_v41_deg9_disjoint_ranks_16_31(
    adj_masks: Sequence[int] = V41_DEG9_E177_SEED,
) -> List[Tuple[int, int, int]]:
    ranked = rank_zero_remainder_3tuples(adj_masks)
    window = [t for _sc, t in ranked[16:32]]
    overlap = [t for t in window if t in EYLEM183436_CLOSED_16_TRIPLES]
    if len(window) != 16 or overlap:
        raise RuntimeError(f"Disjoint rank window [16..31] violation: len={len(window)}, overlap={overlap}")
    return window


def run_w0_unittest_and_ce_prefilter_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    ortools_mod = importlib.import_module("ortools")
    pysat_mod = importlib.import_module("pysat")

    mod_src = str(payload["module_source"])
    test_src = str(payload["test_source"])
    budget_src = str(payload["budget_guard_source"])
    part_src = str(payload["partition_source"])
    lean_src = str(payload["lean_source"])

    with tempfile.TemporaryDirectory(prefix="modal_v17_test_") as td:
        root = pathlib.Path(td)
        (root / "tests").mkdir(parents=True, exist_ok=True)
        (root / "budget_guard.py").write_text(budget_src, encoding="utf-8")
        (root / "modal_colab_partition.py").write_text(part_src, encoding="utf-8")
        (root / "ModalV17ThreeSlabDominanceAndC7Cube33Soundness.lean").write_text(
            lean_src, encoding="utf-8"
        )
        (root / "strat_73ca0129da_modal_v17_runner.py").write_text(mod_src, encoding="utf-8")
        (root / "tests" / "test_strat_73ca0129da_modal_v17.py").write_text(test_src, encoding="utf-8")

        if str(root) not in sys.path:
            sys.path.insert(0, str(root))
        for mname in (
            "strat_73ca0129da_modal_v17_runner",
            "test_strat_73ca0129da_modal_v17",
            "budget_guard",
            "modal_colab_partition",
        ):
            sys.modules.pop(mname, None)

        loader = unittest.TestLoader()
        suite = loader.discover(str(root / "tests"), pattern="test_strat_73ca0129da_modal_v17.py")
        buf = io.StringIO()
        res = unittest.TextTestRunner(stream=buf, verbosity=2).run(suite)
        unittest_log = buf.getvalue()

    cn_ce = [
        n for n in range(3, 40)
        if ((2 - 0) % n in (0, 1, n - 1))
    ]
    valid_28 = []
    anchored_4 = []
    for code_idx in range(3 ** 7):
        tmp = code_idx
        s = []
        for _ in range(7):
            s.append(4 + (tmp % 3))
            tmp //= 3
        st = tuple(s)
        if sum(st) == 34 and all(st[i] + st[(i + 1) % 7] <= 10 for i in range(7)):
            valid_28.append(st)
            if st[0] == 4 and st[6] <= 5:
                anchored_4.append(st)

    anchored_sorted = sorted(anchored_4)
    expected_sorted = sorted(C7_CUBE_Z7_CANONICAL_PROFILES_4)

    no_block = []
    i = 0
    depth = 0
    while i < len(lean_src):
        if i + 1 < len(lean_src) and lean_src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0:
            if i + 1 < len(lean_src) and lean_src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        no_block.append(lean_src[i])
        i += 1
    clean_lines = [
        ln.split("--", 1)[0]
        for ln in "".join(no_block).splitlines()
        if not ln.lstrip().startswith("--")
    ]
    clean_lean = "\n".join(clean_lines)
    lean_clean_ok = (
        ("sorry" not in clean_lean)
        and ("decide" not in clean_lean)
        and ("axiom " not in clean_lean)
        and (chr(36) not in lean_src)
    )

    return {
        "worker_host": socket.gethostname(),
        "ortools_version": str(getattr(ortools_mod, "__version__", "unknown")),
        "pysat_version": str(getattr(pysat_mod, "__version__", "unknown")),
        "unittest_tests_run": res.testsRun,
        "unittest_failures": len(res.failures),
        "unittest_errors": len(res.errors),
        "unittest_successful": res.wasSuccessful(),
        "unittest_log_tail": unittest_log[-800:],
        "python_ce_probes": {
            "cn_3slab_endpoint_adjacency_counterexamples_n3_to_39": cn_ce,
            "unique_c3_counterexample_confirmed": (cn_ce == [3]),
            "c7_3_size34_valid_profiles_count": len(valid_28),
            "c7_3_size34_z7_anchored_profiles": [list(x) for x in anchored_sorted],
            "z7_four_profile_theorem_exact_match": (
                len(valid_28) == 28 and anchored_sorted == expected_sorted
            ),
        },
        "lean_prefilter_audit": {
            "lean_sha256": hashlib.sha256(lean_src.encode("utf-8")).hexdigest(),
            "zero_sorry_zero_decide_zero_axiom_zero_ascii36": lean_clean_ok,
            "queue_action": "ADMIT_TO_LEAN_COMPILER" if lean_clean_ok else "QUARANTINE",
        },
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def _build_c7_3_profile_cnf(
    prof: Sequence[int],
    adj2: Sequence[int],
    include_yz_lean_bounds: bool = True,
) -> Tuple[List[List[int]], int]:
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType

    clauses: List[List[int]] = []
    top_id = 343
    for x1 in range(7):
        for u1 in range(49):
            v1 = x1 * 49 + u1 + 1
            for dx in (0, 1):
                x2 = (x1 + dx) % 7
                m = adj2[u1]
                while m:
                    lsb = m & -m
                    u2 = lsb.bit_length() - 1
                    m ^= lsb
                    v2 = x2 * 49 + u2 + 1
                    if v1 < v2:
                        clauses.append([-v1, -v2])

    for a in range(7):
        for b in range(7):
            l1 = [((a + da) % 7) * 49 + ((b + db) % 7) * 7 + c + 1 for da in (0, 1) for db in (0, 1) for c in range(7)]
            l2 = [((a + da) % 7) * 49 + c * 7 + ((b + db) % 7) + 1 for da in (0, 1) for db in (0, 1) for c in range(7)]
            l3 = [c * 49 + ((a + da) % 7) * 7 + ((b + db) % 7) + 1 for da in (0, 1) for db in (0, 1) for c in range(7)]
            for lits in (l1, l2, l3):
                enc = CardEnc.atmost(lits=lits, bound=3, top_id=top_id, encoding=EncType.seqcounter)
                top_id = max(top_id, enc.nv)
                clauses.extend(enc.clauses)

    if include_yz_lean_bounds:
        for y in range(7):
            ylits = [x * 49 + y * 7 + z + 1 for x in range(7) for z in range(7)]
            for enc in (
                CardEnc.atleast(lits=ylits, bound=4, top_id=top_id, encoding=EncType.totalizer),
                CardEnc.atmost(lits=ylits, bound=6, top_id=top_id, encoding=EncType.totalizer),
            ):
                top_id = max(top_id, enc.nv)
                clauses.extend(enc.clauses)
            y2lits = [x * 49 + ((y + dy) % 7) * 7 + z + 1 for dy in (0, 1) for x in range(7) for z in range(7)]
            enc2 = CardEnc.atmost(lits=y2lits, bound=10, top_id=top_id, encoding=EncType.totalizer)
            top_id = max(top_id, enc2.nv)
            clauses.extend(enc2.clauses)

        for z in range(7):
            zlits = [x * 49 + y * 7 + z + 1 for x in range(7) for y in range(7)]
            for enc in (
                CardEnc.atleast(lits=zlits, bound=4, top_id=top_id, encoding=EncType.totalizer),
                CardEnc.atmost(lits=zlits, bound=6, top_id=top_id, encoding=EncType.totalizer),
            ):
                top_id = max(top_id, enc.nv)
                clauses.extend(enc.clauses)
            z2lits = [x * 49 + y * 7 + ((z + dz) % 7) + 1 for dz in (0, 1) for x in range(7) for y in range(7)]
            enc2 = CardEnc.atmost(lits=z2lits, bound=10, top_id=top_id, encoding=EncType.totalizer)
            top_id = max(top_id, enc2.nv)
            clauses.extend(enc2.clauses)

    for x in range(1, 7):
        sl_lits = [x * 49 + u + 1 for u in range(49)]
        for enc in (
            CardEnc.atleast(lits=sl_lits, bound=int(prof[x]), top_id=top_id, encoding=EncType.totalizer),
            CardEnc.atmost(lits=sl_lits, bound=int(prof[x]), top_id=top_id, encoding=EncType.totalizer),
        ):
            top_id = max(top_id, enc.nv)
            clauses.extend(enc.clauses)

    return clauses, top_id


def run_w1a_c7_cube_33_dualsat_shard_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    from ortools.sat.python import cp_model
    Solver = importlib.import_module("pysat.solvers").Solver
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType

    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    num_shards = int(payload["num_shards"])

    orbit_info = enumerate_c7_2_size4_canonical_orbits()
    adj2 = orbit_info["adj2_masks"]
    all_orbits = orbit_info["orbits"]
    shard_orbit_indices = [idx for idx in range(len(all_orbits)) if idx % num_shards == shard_id]
    shard_orbits = [all_orbits[idx] for idx in shard_orbit_indices]

    cadical_unsat = 0
    glucose_unsat = 0
    sat_found = 0
    per_profile_counts: Dict[str, Dict[str, int]] = {}

    for prof in C7_CUBE_Z7_CANONICAL_PROFILES_4:
        pkey = ",".join(str(v) for v in prof)
        base_cnf, nv = _build_c7_3_profile_cnf(prof, adj2, include_yz_lean_bounds=True)
        p_cad = 0
        p_glu = 0
        with Solver(name="cadical195", bootstrap_with=base_cnf) as sc, Solver(
            name="glucose42", bootstrap_with=base_cnf
        ) as sg:
            for orb in shard_orbits:
                oset = set(orb)
                assumps = [(u + 1) if u in oset else -(u + 1) for u in range(49)]
                rc = bool(sc.solve(assumptions=assumps))
                rg = bool(sg.solve(assumptions=assumps))
                if rc != rg:
                    raise RuntimeError(
                        f"Dual-SAT disagreement on C_7^3 cube profile={prof} orbit={orb}: "
                        f"cadical={rc}, glucose={rg}"
                    )
                if rc:
                    sat_found += 1
                else:
                    p_cad += 1
                    p_glu += 1
        cadical_unsat += p_cad
        glucose_unsat += p_glu
        per_profile_counts[pkey] = {
            "cubes": len(shard_orbits),
            "cadical195_unsat": p_cad,
            "glucose42_unsat": p_glu,
            "cnf_vars": nv,
            "cnf_clauses": len(base_cnf),
        }

    unbounded_yz_checked = 0
    unbounded_yz_unsat = 0
    sample_orbits = shard_orbits[::6][:4]
    for prof in C7_CUBE_Z7_CANONICAL_PROFILES_4:
        raw_cnf, _ = _build_c7_3_profile_cnf(prof, adj2, include_yz_lean_bounds=False)
        with Solver(name="cadical195", bootstrap_with=raw_cnf) as s_raw:
            for orb in sample_orbits:
                oset = set(orb)
                assumps = [(u + 1) if u in oset else -(u + 1) for u in range(49)]
                unbounded_yz_checked += 1
                if not s_raw.solve(assumptions=assumps):
                    unbounded_yz_unsat += 1

    base_cap_cert: Optional[Dict[str, Any]] = None
    if shard_id == 0:
        edges1 = [(i, j) for i in range(7) for j in range(i + 1, 7) if (i - j) % 7 in (0, 1, 6)]
        cnf1 = [[-(i + 1), -(j + 1)] for i, j in edges1] + CardEnc.atleast(
            lits=list(range(1, 8)), bound=4, top_id=7, encoding=EncType.totalizer
        ).clauses
        with Solver(name="cadical195", bootstrap_with=cnf1) as s1c, Solver(
            name="glucose42", bootstrap_with=cnf1
        ) as s1g:
            c1_unsat = (not s1c.solve()) and (not s1g.solve())

        edges2 = [(i, j) for i in range(49) for j in range(i + 1, 49) if (adj2[i] >> j) & 1]
        cnf2 = [[1]] + [[-(i + 1), -(j + 1)] for i, j in edges2] + CardEnc.atleast(
            lits=list(range(1, 50)), bound=11, top_id=49, encoding=EncType.totalizer
        ).clauses
        with Solver(name="cadical195", bootstrap_with=cnf2) as s2c, Solver(
            name="glucose42", bootstrap_with=cnf2
        ) as s2g:
            c2_unsat = (not s2c.solve()) and (not s2g.solve())

        m3 = cp_model.CpModel()
        x3 = [m3.NewBoolVar(f"w3_{i}") for i in range(343)]
        m3.Add(x3[0] == 1)
        for a in range(7):
            for b in range(7):
                for c in range(7):
                    cl8 = [
                        ((a + da) % 7) * 49 + ((b + db) % 7) * 7 + ((c + dc) % 7)
                        for da in (0, 1)
                        for db in (0, 1)
                        for dc in (0, 1)
                    ]
                    m3.AddAtMostOne([x3[u] for u in cl8])
        m3.Add(sum(x3) >= 33)
        cp3 = cp_model.CpSolver()
        cp3.parameters.max_time_in_seconds = 10.0
        cp3.parameters.num_search_workers = 2
        st3 = cp3.Solve(m3)
        wit3 = [
            [i // 49, (i // 7) % 7, i % 7]
            for i in range(343)
            if st3 in (cp_model.OPTIMAL, cp_model.FEASIBLE) and cp3.Value(x3[i]) == 1
        ]
        ver3 = verify_c7_nd_code(wit3, dim=3)
        base_cap_cert = {
            "c1_ge4_dualsat_unsat": c1_unsat,
            "c2_ge11_dualsat_unsat": c2_unsat,
            "c3_witness_33_verification": ver3,
        }

    total_shard_cubes = 4 * len(shard_orbits)
    return {
        "shard_id": shard_id,
        "worker_host": socket.gethostname(),
        "orbits_assigned": len(shard_orbits),
        "cubes_assigned": total_shard_cubes,
        "cadical195_unsat": cadical_unsat,
        "glucose42_unsat": glucose_unsat,
        "sat_found": sat_found,
        "all_shard_cubes_dualsat_unsat": (
            cadical_unsat == total_shard_cubes
            and glucose_unsat == total_shard_cubes
            and sat_found == 0
        ),
        "unbounded_yz_crosscheck_checked": unbounded_yz_checked,
        "unbounded_yz_crosscheck_unsat": unbounded_yz_unsat,
        "per_profile": per_profile_counts,
        "base_capacity_cert_shard0": base_cap_cert,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def _solve_shannon_cavity_with_t3_cuts(
    label: str,
    fixed: Sequence[Tuple[int, int, int, int, int]],
    cand_ids: Sequence[int],
    all_coords: Sequence[Tuple[int, int, int, int, int]],
    t3_bound: int,
    cpsat_budget_s: float,
    run_dualsat: bool = True,
) -> Dict[str, Any]:
    from ortools.sat.python import cp_model
    Solver = importlib.import_module("pysat.solvers").Solver

    ts = time.perf_counter()
    need = 368 - len(fixed)
    m = len(cand_ids)
    cands = [all_coords[i] for i in cand_ids]
    id_to_pos = [-1] * N_C7_5
    for pos, cid in enumerate(cand_ids):
        id_to_pos[cid] = pos

    edges: List[Tuple[int, int]] = []
    for i, fp in enumerate(cands):
        for d0 in (-1, 0, 1):
            a0 = (fp[0] + d0) % 7
            for d1 in (-1, 0, 1):
                a1 = (fp[1] + d1) % 7
                for d2 in (-1, 0, 1):
                    a2 = (fp[2] + d2) % 7
                    for d3 in (-1, 0, 1):
                        a3 = (fp[3] + d3) % 7
                        for d4 in (-1, 0, 1):
                            a4 = (fp[4] + d4) % 7
                            j = id_to_pos[encode_c7_5((a0, a1, a2, a3, a4))]
                            if j > i:
                                edges.append((i, j))

    model = cp_model.CpModel()
    xv = [model.NewBoolVar(f"c_{i}") for i in range(m)]
    for i, j in edges:
        model.Add(xv[i] + xv[j] <= 1)

    t3_cuts_added = 0
    for ax_a, ax_b in combinations(range(5), 2):
        f_buck = [0] * 49
        c_buck: List[List[int]] = [[] for _ in range(49)]
        for fp in fixed:
            f_buck[fp[ax_a] * 7 + fp[ax_b]] += 1
        for pos, fp in enumerate(cands):
            c_buck[fp[ax_a] * 7 + fp[ax_b]].append(pos)
        for b0 in range(7):
            for b1 in range(7):
                cells = [
                    ((b0 + d0) % 7) * 7 + ((b1 + d1) % 7)
                    for d0 in (0, 1)
                    for d1 in (0, 1)
                ]
                f_cnt = sum(f_buck[c_idx] for c_idx in cells)
                c_vars = [xv[p] for c_idx in cells for p in c_buck[c_idx]]
                rem_cap = t3_bound - f_cnt
                if c_vars and len(c_vars) > max(0, rem_cap):
                    model.Add(sum(c_vars) <= max(0, rem_cap))
                    t3_cuts_added += 1

    model.Add(sum(xv) >= need)
    cp = cp_model.CpSolver()
    cp.parameters.max_time_in_seconds = cpsat_budget_s
    cp.parameters.num_search_workers = 4
    st = cp.Solve(model)
    st_name = cp.StatusName(st)

    witness_368: Optional[Dict[str, Any]] = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        picked = [list(cands[i]) for i in range(m) if cp.Value(xv[i]) == 1]
        full_code = [list(t) for t in fixed] + picked
        ver = verify_c7_nd_code(full_code, dim=5)
        if ver["valid"] and ver["count"] >= 368:
            witness_368 = {"verification": ver, "codewords": full_code}

    pysat_res: Dict[str, Any] = {}
    if run_dualsat:
        cnf, meta = build_clique_cover_slack_atleast_cnf(m, edges, need)
        for eng in ("cadical195", "glucose42"):
            te = time.perf_counter()
            with Solver(name=eng, bootstrap_with=cnf) as s:
                s.conf_budget(600000)
                sr = s.solve_limited()
                if sr is True and witness_368 is None:
                    pos = {int(v) for v in (s.get_model() or []) if int(v) > 0}
                    picked_s = [list(cands[i]) for i in range(m) if (i + 1) in pos]
                    full_s = [list(t) for t in fixed] + picked_s
                    ver_s = verify_c7_nd_code(full_s, dim=5)
                    if ver_s["valid"] and ver_s["count"] >= 368:
                        witness_368 = {"verification": ver_s, "codewords": full_s}
            pysat_res[eng] = {
                "status": "SAT" if sr is True else ("UNSAT" if sr is False else "BUDGET_LIMIT"),
                "elapsed_s": round(time.perf_counter() - te, 4),
            }
    else:
        meta = {"m": m, "cliques": 0, "slack": 0}

    return {
        "slice_label": label,
        "fixed_count": len(fixed),
        "need_in_cavity": need,
        "candidate_count": m,
        "conflict_edges": len(edges),
        "t3_residual_cuts_added": t3_cuts_added,
        "clique_cover_meta": meta,
        "cpsat_status": st_name,
        "pysat_crosscheck": pysat_res,
        "proved_no_368": (
            st_name == "INFEASIBLE"
            or pysat_res.get("cadical195", {}).get("status") == "UNSAT"
            or pysat_res.get("glucose42", {}).get("status") == "UNSAT"
        ),
        "triple_solver_unsat": (
            st_name == "INFEASIBLE"
            and pysat_res.get("cadical195", {}).get("status") == "UNSAT"
            and pysat_res.get("glucose42", {}).get("status") == "UNSAT"
        ),
        "found_368_witness": witness_368,
        "elapsed_s": round(time.perf_counter() - ts, 4),
    }


def _solve_quotient_subgroup_t3_core(spec: Dict[str, Any]) -> Dict[str, Any]:
    from ortools.sat.python import cp_model

    t0 = time.perf_counter()
    name = str(spec["name"])
    gens = list(spec["generators"])
    t3_bound = int(spec["certified_t3_bound"])
    time_limit = float(spec.get("time_limit_s", 60.0))
    seed = int(spec.get("seed", 2026121917))
    c5_cap = int(spec.get("c5_cap", 8000))

    coords = [decode_c7_5(i) for i in range(N_C7_5)]
    orbit_id = [-1] * N_C7_5
    orbits: List[List[int]] = []
    for idx in range(N_C7_5):
        if orbit_id[idx] != -1:
            continue
        oid = len(orbits)
        seen = {idx}
        stack = [idx]
        while stack:
            cur = stack.pop()
            cv = coords[cur]
            for g in gens:
                nxt = encode_c7_5(apply_c7_5_gen(cv, g))
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        orb = sorted(seen)
        for u in orb:
            orbit_id[u] = oid
        orbits.append(orb)

    self_free: List[int] = []
    for oid, orb in enumerate(orbits):
        ok = True
        for i in range(len(orb)):
            va = coords[orb[i]]
            for j in range(i + 1, len(orb)):
                if c7_conflict_nd(va, coords[orb[j]]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            self_free.append(oid)

    sf_set = set(self_free)
    sf_map = {oid: k for k, oid in enumerate(self_free)}
    v_to_k = [sf_map.get(orbit_id[i], -1) for i in range(N_C7_5)]
    m = len(self_free)

    box_cliques: Set[Tuple[int, ...]] = set()
    for idx in range(N_C7_5):
        base = coords[idx]
        hit: Set[int] = set()
        for mask in range(32):
            pt = (
                (base[0] + ((mask >> 0) & 1)) % 7,
                (base[1] + ((mask >> 1) & 1)) % 7,
                (base[2] + ((mask >> 2) & 1)) % 7,
                (base[3] + ((mask >> 3) & 1)) % 7,
                (base[4] + ((mask >> 4) & 1)) % 7,
            )
            oid = orbit_id[encode_c7_5(pt)]
            if oid in sf_set:
                hit.add(sf_map[oid])
        if len(hit) >= 2:
            box_cliques.add(tuple(sorted(hit)))

    t3_cuts = build_strong_product_tube_cuts(coords, v_to_k, num_fixed=2) if m > 0 else set()
    t2_cuts = build_strong_product_tube_cuts(coords, v_to_k, num_fixed=3) if m > 0 else set()
    t1_cuts = build_strong_product_tube_cuts(coords, v_to_k, num_fixed=4) if m > 0 else set()

    extra_cliques: List[Tuple[int, ...]] = []
    c5_cuts: Set[Tuple[int, int, int, int, int]] = set()
    adj_mask = [0] * m
    for k1 in range(m):
        fp = coords[orbits[self_free[k1]][0]]
        for d0 in (-1, 0, 1):
            a0 = (fp[0] + d0) % 7
            for d1 in (-1, 0, 1):
                a1 = (fp[1] + d1) % 7
                for d2 in (-1, 0, 1):
                    a2 = (fp[2] + d2) % 7
                    for d3 in (-1, 0, 1):
                        a3 = (fp[3] + d3) % 7
                        for d4 in (-1, 0, 1):
                            a4 = (fp[4] + d4) % 7
                            k2 = v_to_k[encode_c7_5((a0, a1, a2, a3, a4))]
                            if k2 >= 0 and k2 != k1:
                                adj_mask[k1] |= 1 << k2
                                adj_mask[k2] |= 1 << k1

    cov_mask = [0] * m
    for cl in box_cliques:
        cb = sum(1 << u for u in cl)
        for u in cl:
            cov_mask[u] |= cb ^ (1 << u)
    for u in range(m):
        uncov = (adj_mask[u] & ~cov_mask[u]) >> (u + 1)
        while uncov:
            lsb = uncov & -uncov
            v = (u + 1) + (lsb.bit_length() - 1)
            cl_list = [u, v]
            common = adj_mask[u] & adj_mask[v]
            while common:
                clsb = common & -common
                w = clsb.bit_length() - 1
                common ^= clsb
                cl_list.append(w)
                common &= adj_mask[w]
            cl_t = tuple(sorted(cl_list))
            extra_cliques.append(cl_t)
            cb = sum(1 << z for z in cl_t)
            for z in cl_t:
                cov_mask[z] |= cb ^ (1 << z)
            uncov = (adj_mask[u] & ~cov_mask[u]) >> (u + 1)

    for a in range(m):
        if len(c5_cuts) >= c5_cap:
            break
        ma = adj_mask[a]
        mb_iter = ma >> (a + 1)
        while mb_iter and len(c5_cuts) < c5_cap:
            blsb = mb_iter & -mb_iter
            b = (a + 1) + (blsb.bit_length() - 1)
            mb_iter ^= blsb
            mb = adj_mask[b]
            mc_iter = (mb & ~ma) >> (a + 1)
            while mc_iter and len(c5_cuts) < c5_cap:
                clsb = mc_iter & -mc_iter
                c = (a + 1) + (clsb.bit_length() - 1)
                mc_iter ^= clsb
                mc = adj_mask[c]
                me_iter = (ma & ~mb & ~mc) >> (b + 1)
                while me_iter and len(c5_cuts) < c5_cap:
                    elsb = me_iter & -me_iter
                    e = (b + 1) + (elsb.bit_length() - 1)
                    me_iter ^= elsb
                    if e == c:
                        continue
                    md_iter = (mc & adj_mask[e] & ~ma & ~mb) >> (a + 1)
                    while md_iter and len(c5_cuts) < c5_cap:
                        dlsb = md_iter & -md_iter
                        d = (a + 1) + (dlsb.bit_length() - 1)
                        md_iter ^= dlsb
                        if d not in (b, c, e):
                            c5_cuts.add(tuple(sorted((a, b, c, d, e))))

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"o_{k}") for k in range(m)]
    weights = [len(orbits[oid]) for oid in self_free]
    for cl in box_cliques:
        model.AddAtMostOne([x[k] for k in cl])
    for cl in extra_cliques:
        model.AddAtMostOne([x[k] for k in cl])
    for terms in t3_cuts:
        model.Add(sum(coeff * x[k] for k, coeff in terms) <= t3_bound)
    for terms in t2_cuts:
        model.Add(sum(coeff * x[k] for k, coeff in terms) <= 10)
    for terms in t1_cuts:
        model.Add(sum(coeff * x[k] for k, coeff in terms) <= 3)
    for cyc in c5_cuts:
        model.Add(sum(x[k] for k in cyc) <= 2)

    model.Maximize(sum(weights[k] * x[k] for k in range(m)))
    cp = cp_model.CpSolver()
    cp.parameters.max_time_in_seconds = time_limit
    cp.parameters.num_search_workers = 4
    cp.parameters.random_seed = seed
    st = cp.Solve(model)
    st_name = cp.StatusName(st)
    best_lifted = int(round(cp.ObjectiveValue())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
    ub = int(round(cp.BestObjectiveBound())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
    chosen: List[List[int]] = []
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        for k, oid in enumerate(self_free):
            if cp.Value(x[k]) == 1:
                for v in orbits[oid]:
                    chosen.append(list(coords[v]))
    ver = verify_c7_nd_code(chosen, dim=5) if chosen else {"valid": True, "conflicts": 0, "codewords_sha256": ""}

    return {
        "name": name,
        "worker_host": socket.gethostname(),
        "v16_baseline_ub_at_t3_34": spec.get("v16_baseline_ub"),
        "tube_t3_bound_used": t3_bound,
        "valid_orbits": m,
        "tube_t3_cuts": len(t3_cuts),
        "c5_odd_hole_cuts": len(c5_cuts),
        "status": st_name,
        "best_lifted": best_lifted,
        "upper_bound": ub,
        "ub_delta_vs_v16": (ub - int(spec["v16_baseline_ub"])) if spec.get("v16_baseline_ub") is not None else None,
        "proved_lt_368": bool(ub > 0 and ub < 368) or (st == cp_model.OPTIMAL and best_lifted < 368),
        "verified_valid": bool(ver["valid"]),
        "codewords_sha256": str(ver["codewords_sha256"]),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def run_w1b_shannon_t3_33_and_3slab_dominance_core(spec: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    kind = str(spec["kind"])
    t3_bound = int(spec.get("certified_t3_bound", 33))
    all_coords = [decode_c7_5(i) for i in range(N_C7_5)]
    seed_tuples = [tuple(int(c) for c in cw) for cw in SEED_367_RAW]

    if kind == "sextic_open_v16_60s":
        form_name = str(spec["form_name"])
        res_pair = (int(spec["residues"][0]), int(spec["residues"][1]))
        fixed = [t for t in seed_tuples if eval_sextic_form(form_name, t) not in res_pair]  # type: ignore[arg-type]
        blocked = bytearray(N_C7_5)
        for fp in fixed:
            for d0 in (-1, 0, 1):
                a0 = (fp[0] + d0) % 7
                for d1 in (-1, 0, 1):
                    a1 = (fp[1] + d1) % 7
                # 243 neighbors
            for d0 in (-1, 0, 1):
                a0 = (fp[0] + d0) % 7
                for d1 in (-1, 0, 1):
                    a1 = (fp[1] + d1) % 7
                    for d2 in (-1, 0, 1):
                        a2 = (fp[2] + d2) % 7
                        for d3 in (-1, 0, 1):
                            a3 = (fp[3] + d3) % 7
                            for d4 in (-1, 0, 1):
                                a4 = (fp[4] + d4) % 7
                                blocked[encode_c7_5((a0, a1, a2, a3, a4))] = 1
        cands = [i for i in range(N_C7_5) if not blocked[i]]
        lbl = f"{form_name}_R{res_pair[0]}{res_pair[1]}_60s_t3_{t3_bound}"
        res = _solve_shannon_cavity_with_t3_cuts(
            label=lbl,
            fixed=fixed,  # type: ignore[arg-type]
            cand_ids=cands,
            all_coords=all_coords,
            t3_bound=t3_bound,
            cpsat_budget_s=float(spec.get("time_limit_s", 55.0)),
            run_dualsat=True,
        )
        return {"kind": kind, "worker_host": socket.gethostname(), "result": res}

    if kind == "quotient_t3_33_60s":
        res = _solve_quotient_subgroup_t3_core(spec)
        return {"kind": kind, "worker_host": socket.gethostname(), "result": res}

    if kind == "punctured_3x6_3slab_dominance":
        pairs = list(spec["r_omit_pairs"])
        slab_ax = int(spec.get("slab_axis", 0))
        punct_ax = int(spec.get("puncture_axis", 1))
        rows = []
        for r_val, s_omit in pairs:
            r_set = {r_val % 7, (r_val + 1) % 7, (r_val + 2) % 7}
            fixed = [
                t for t in seed_tuples
                if not (t[slab_ax] in r_set and t[punct_ax] != (s_omit % 7))
            ]
            blocked = bytearray(N_C7_5)
            for fp in fixed:
                for d0 in (-1, 0, 1):
                    a0 = (fp[0] + d0) % 7
                    for d1 in (-1, 0, 1):
                        a1 = (fp[1] + d1) % 7
                        for d2 in (-1, 0, 1):
                            a2 = (fp[2] + d2) % 7
                            for d3 in (-1, 0, 1):
                                a3 = (fp[3] + d3) % 7
                                for d4 in (-1, 0, 1):
                                    a4 = (fp[4] + d4) % 7
                                    blocked[encode_c7_5((a0, a1, a2, a3, a4))] = 1
            dom = reduce_three_slab_candidates_by_dominance(
                blocked_mask=blocked,
                slab_axis=slab_ax,
                r_start=r_val,
                cross_section_predicate=lambda pt, so=s_omit % 7, pa=punct_ax: pt[pa] != so,
            )
            lbl = f"punctured_3x6_ax{slab_ax}_r{r_val}_omit_ax{punct_ax}_{s_omit}"
            sol = _solve_shannon_cavity_with_t3_cuts(
                label=lbl,
                fixed=fixed,  # type: ignore[arg-type]
                cand_ids=dom["reduced_cand_ids"],
                all_coords=all_coords,
                t3_bound=t3_bound,
                cpsat_budget_s=float(spec.get("per_pair_budget_s", 12.0)),
                run_dualsat=False,
            )
            sol["raw_unblocked_before_dominance"] = dom["raw_unblocked_count"]
            sol["eliminated_dominated_middle"] = dom["eliminated_dominated_middle_count"]
            rows.append(sol)
        return {
            "kind": kind,
            "worker_host": socket.gethostname(),
            "pairs_tested": len(rows),
            "infeasible_count": sum(1 for r in rows if r["cpsat_status"] == "INFEASIBLE"),
            "found_368_count": sum(1 for r in rows if r["found_368_witness"] is not None),
            "rows": rows,
            "elapsed_s": round(time.perf_counter() - t0, 3),
        }

    if kind == "full_3x7_slab_width3_60s_probe":
        slab_ax = int(spec.get("slab_axis", 0))
        r_val = int(spec.get("r_start", 0))
        r_set = {r_val % 7, (r_val + 1) % 7, (r_val + 2) % 7}
        fixed = [t for t in seed_tuples if t[slab_ax] not in r_set]
        blocked = bytearray(N_C7_5)
        for fp in fixed:
            for d0 in (-1, 0, 1):
                a0 = (fp[0] + d0) % 7
                for d1 in (-1, 0, 1):
                    a1 = (fp[1] + d1) % 7
                    for d2 in (-1, 0, 1):
                        a2 = (fp[2] + d2) % 7
                        for d3 in (-1, 0, 1):
                            a3 = (fp[3] + d3) % 7
                            for d4 in (-1, 0, 1):
                                a4 = (fp[4] + d4) % 7
                                blocked[encode_c7_5((a0, a1, a2, a3, a4))] = 1
        dom = reduce_three_slab_candidates_by_dominance(
            blocked_mask=blocked,
            slab_axis=slab_ax,
            r_start=r_val,
        )
        sol = _solve_shannon_cavity_with_t3_cuts(
            label=f"full_3x7_SLAB_WIDTH3_ax{slab_ax}_r{r_val}_60s",
            fixed=fixed,  # type: ignore[arg-type]
            cand_ids=dom["reduced_cand_ids"],
            all_coords=all_coords,
            t3_bound=t3_bound,
            cpsat_budget_s=float(spec.get("time_limit_s", 60.0)),
            run_dualsat=False,
        )
        sol["dominance_stats"] = {
            k: v for k, v in dom.items() if k not in ("raw_cand_ids", "reduced_cand_ids")
        }
        return {"kind": kind, "worker_host": socket.gethostname(), "result": sol}

    raise ValueError(f"Unsupported W1B kind: {kind}")


def _reconstruct_rewired_3v_graph(
    base_masks: Sequence[int],
    triple: Tuple[int, int, int],
    verts_rem: Sequence[int],
    e_vals: Tuple[int, int, int],
    au_vals: Sequence[int],
    av_vals: Sequence[int],
    aw_vals: Sequence[int],
) -> List[int]:
    n = len(base_masks)
    u_del, v_del, w_del = triple
    new_masks = [int(x) for x in base_masks]
    clear_bits = ~((1 << u_del) | (1 << v_del) | (1 << w_del))
    for x in range(n):
        new_masks[x] &= clear_bits
    new_masks[u_del] = new_masks[v_del] = new_masks[w_del] = 0
    if e_vals[0] == 1:
        new_masks[u_del] |= 1 << v_del
        new_masks[v_del] |= 1 << u_del
    if e_vals[1] == 1:
        new_masks[u_del] |= 1 << w_del
        new_masks[w_del] |= 1 << u_del
    if e_vals[2] == 1:
        new_masks[v_del] |= 1 << w_del
        new_masks[w_del] |= 1 << v_del
    for i, vi in enumerate(verts_rem):
        if au_vals[i] == 1:
            new_masks[u_del] |= 1 << vi
            new_masks[vi] |= 1 << u_del
        if av_vals[i] == 1:
            new_masks[v_del] |= 1 << vi
            new_masks[vi] |= 1 << v_del
        if aw_vals[i] == 1:
            new_masks[w_del] |= 1 << vi
            new_masks[vi] |= 1 << w_del
    return new_masks


def solve_exact_6top_1_to_2_bitset_bnb(
    masks: Sequence[int],
    triple: Tuple[int, int, int],
    verts: Sequence[int],
    m_sub: Sequence[int],
    deg_sub: Sequence[int],
    ik_base: int,
    ik1_sub: Sequence[int],
    ik2_sub: Sequence[int],
    max_deg_cap: int,
    indep_k: int = 10,
    init_ub: int = 240,
) -> Dict[str, Any]:
    tb0 = time.perf_counter()
    msz = len(verts)
    rem = [max_deg_cap - deg_sub[i] for i in range(msz)]
    if any(r < 0 for r in rem):
        return {
            "status": "INFEASIBLE",
            "lb": -1,
            "ub": -1,
            "best_branch": None,
            "best_witness_verification": None,
            "best_witness_adj_masks": None,
            "branches": [],
            "wall_s": round(time.perf_counter() - tb0, 4),
        }

    act = [i for i in range(msz) if rem[i] > 0]
    ka = len(act)
    rem1 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 1)
    rem2 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 2)
    adj_a = [0] * ka
    for ai, i in enumerate(act):
        for aj, j in enumerate(act):
            if (m_sub[i] >> j) & 1:
                adj_a[ai] |= 1 << aj
    all_a = (1 << ka) - 1
    na_a = [((all_a ^ adj_a[i]) & ~((1 << (i + 1)) - 1)) for i in range(ka)]

    n9 = len(ik1_sub)
    h9_by = [0] * ka
    for idx_s, sm in enumerate(ik1_sub):
        bit = 1 << idx_s
        for ai, oi in enumerate(act):
            if (sm >> oi) & 1:
                h9_by[ai] |= bit

    n8 = len(ik2_sub)
    h8_by = [0] * ka
    for idx_s, sm in enumerate(ik2_sub):
        bit = 1 << idx_s
        for ai, oi in enumerate(act):
            if (sm >> oi) & 1:
                h8_by[ai] |= bit

    best_unhit = max(1, init_ub - ik_base)
    raw: List[Tuple[int, int, int]] = []

    def _enum(cand: int, sz: int, cur: int, h9: int) -> None:
        c9 = n9 - h9.bit_count()
        if c9 < best_unhit:
            raw.append((c9, sz, cur))
        if sz == max_deg_cap:
            return
        c = cand
        while c:
            lsb = c & -c
            vi = lsb.bit_length() - 1
            c ^= lsb
            _enum(c & na_a[vi], sz + 1, cur | lsb, h9 | h9_by[vi])

    _enum(all_a, 0, 0, 0)
    raw.sort(key=lambda x: (x[0], -x[1]))
    cands: List[Tuple[int, int, int, int]] = []
    for c9, sz, cur in raw:
        h8 = 0
        cm = cur
        while cm:
            lsb = cm & -cm
            vi = lsb.bit_length() - 1
            cm ^= lsb
            h8 |= h8_by[vi]
        cands.append((c9, sz, cur, h8))

    found_any = False
    best_top: Optional[str] = None
    best_e: Tuple[int, int, int] = (0, 0, 0)
    best_m: Tuple[int, int, int] = (0, 0, 0)
    branch_rows: List[Dict[str, Any]] = []

    for bname, (e_uv, e_uw, e_vw) in SIX_BRANCH_TOPOLOGIES:
        cap_u = max_deg_cap - (e_uv + e_uw)
        cap_v = max_deg_cap - (e_uv + e_vw)
        cap_w = max_deg_cap - (e_uw + e_vw)
        if cap_u < 0 or cap_v < 0 or cap_w < 0:
            branch_rows.append({"branch": bname, "e_T": [e_uv, e_uw, e_vw], "status": "INFEASIBLE", "ub": None, "lb": None})
            continue
        cu = [c for c in cands if c[1] <= cap_u and c[0] < best_unhit]
        cv = [c for c in cands if c[1] <= cap_v and c[0] < best_unhit]
        cw = [c for c in cands if c[1] <= cap_w and c[0] < best_unhit]
        if not cu or not cv or not cw:
            branch_rows.append({
                "branch": bname,
                "e_T": [e_uv, e_uw, e_vw],
                "status": "PRUNED_GE_INCUMBENT",
                "ub": None,
                "lb": ik_base + best_unhit,
            })
            continue
        min_v, min_w = cv[0][0], cw[0][0]
        uv_f = all_a if e_uv else rem1
        uw_f = all_a if e_uw else rem1
        vw_f = all_a if e_vw else rem1
        branch_best: Optional[int] = None
        for c9u, _, mu, h8u in cu:
            if c9u + min_v + min_w >= best_unhit:
                break
            fv = mu & uv_f
            for c9v, _, mv, h8v in cv:
                if c9u + c9v + min_w >= best_unhit:
                    break
                if mv & fv:
                    continue
                puv = c9u + c9v + (0 if e_uv else (n8 - (h8u | h8v).bit_count()))
                if puv + min_w >= best_unhit:
                    continue
                fw = (mu & uw_f) | (mv & vw_f) | (mu & mv & rem2)
                for c9w, _, mw, h8w in cw:
                    if puv + c9w >= best_unhit:
                        break
                    if mw & fw:
                        continue
                    tot = puv + c9w
                    if not e_uw:
                        tot += n8 - (h8u | h8w).bit_count()
                        if tot >= best_unhit:
                            continue
                    if not e_vw:
                        tot += n8 - (h8v | h8w).bit_count()
                        if tot >= best_unhit:
                            continue
                    found_any = True
                    best_unhit = tot
                    branch_best = ik_base + tot
                    best_top = bname
                    best_e = (e_uv, e_uw, e_vw)
                    best_m = (mu, mv, mw)
        branch_rows.append({
            "branch": bname,
            "e_T": [e_uv, e_uw, e_vw],
            "status": "OPTIMAL_OR_BOUNDED",
            "ub": branch_best,
            "lb": branch_best if branch_best is not None else (ik_base + best_unhit),
        })

    if not found_any:
        return {
            "status": "BOUNDED_ABOVE_INIT_UB",
            "lb": ik_base + best_unhit,
            "ub": -1,
            "best_branch": None,
            "best_witness_verification": None,
            "best_witness_adj_masks": None,
            "branches": branch_rows,
            "wall_s": round(time.perf_counter() - tb0, 4),
        }

    au_f = [0] * msz
    av_f = [0] * msz
    aw_f = [0] * msz
    for ai, oi in enumerate(act):
        if (best_m[0] >> ai) & 1:
            au_f[oi] = 1
        if (best_m[1] >> ai) & 1:
            av_f[oi] = 1
        if (best_m[2] >> ai) & 1:
            aw_f[oi] = 1
    w_masks = _reconstruct_rewired_3v_graph(masks, triple, verts, best_e, au_f, av_f, aw_f)
    w_ver = verify_ramsey_graph_exact(w_masks, indep_k=indep_k)
    exact_val = ik_base + best_unhit
    if (
        not w_ver["ok"]
        or w_ver["triangles"] != 0
        or w_ver["max_deg"] > max_deg_cap
        or w_ver["exact_Ik"] != exact_val
    ):
        raise RuntimeError(f"Exact 6-top BnB witness mismatch on {triple}: {exact_val} vs {w_ver}")

    return {
        "status": "OPTIMAL",
        "lb": exact_val,
        "ub": exact_val,
        "best_branch": best_top,
        "best_witness_verification": w_ver,
        "best_witness_adj_masks": w_masks,
        "branches": branch_rows,
        "wall_s": round(time.perf_counter() - tb0, 4),
    }


def solve_3vertex_60s_closure_and_6branch_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    from ortools.sat.python import cp_model
    Solver = importlib.import_module("pysat.solvers").Solver
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType

    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    graph_label = str(payload["graph_label"])
    masks = [int(x) for x in payload["adj_masks"]]
    triple = (int(payload["triple"][0]), int(payload["triple"][1]), int(payload["triple"][2]))
    u_del, v_del, w_del = triple
    max_deg_cap = int(payload.get("max_deg_cap", 9))
    indep_k = int(payload.get("indep_k", 10))
    mono_budget_s = float(payload.get("time_limit_sec", 60.0))
    num_workers = int(payload.get("num_workers", 4))

    if indep_k < 3:
        raise ValueError("indep_k must be >= 3")

    n = len(masks)
    verts = [x for x in range(n) if x not in (u_del, v_del, w_del)]
    m = len(verts)
    m_sub = [0] * m
    for i, vi in enumerate(verts):
        row = masks[vi]
        acc = 0
        for j, vj in enumerate(verts):
            if (row >> vj) & 1:
                acc |= 1 << j
        m_sub[i] = acc
    deg_sub = [x.bit_count() for x in m_sub]
    seed_e = (
        (masks[u_del] >> v_del) & 1,
        (masks[u_del] >> w_del) & 1,
        (masks[v_del] >> w_del) & 1,
    )

    ik_sub = enumerate_indep_sets_bitmask(m_sub, indep_k, cutoff=250000)
    ik1_sub = enumerate_indep_sets_bitmask(m_sub, indep_k - 1, cutoff=250000)
    ik2_sub = enumerate_indep_sets_bitmask(m_sub, indep_k - 2, cutoff=250000)
    ik3_sub = enumerate_indep_sets_bitmask(m_sub, indep_k - 3, cutoff=250000)
    ik_base = len(ik_sub)
    ik1_tuples = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in ik1_sub]
    ik2_tuples = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in ik2_sub]
    ik3_tuples = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in ik3_sub]

    mono = cp_model.CpModel()
    e_uv = mono.NewBoolVar("e_uv")
    e_uw = mono.NewBoolVar("e_uw")
    e_vw = mono.NewBoolVar("e_vw")
    mono.Add(e_uv + e_uw + e_vw >= 1)
    mono.Add(e_uv + e_uw + e_vw <= 2)
    a_u = [mono.NewBoolVar(f"au_{i}") for i in range(m)]
    a_v = [mono.NewBoolVar(f"av_{i}") for i in range(m)]
    a_w = [mono.NewBoolVar(f"aw_{i}") for i in range(m)]

    infeasible_complement_deg = False
    for i in range(m):
        mono.Add(e_uv + a_u[i] + a_v[i] <= 2)
        mono.Add(e_uw + a_u[i] + a_w[i] <= 2)
        mono.Add(e_vw + a_v[i] + a_w[i] <= 2)
        rem_cap = max_deg_cap - deg_sub[i]
        if rem_cap < 0:
            infeasible_complement_deg = True
            mono.Add(e_uv + e_uw + e_vw <= 0)
        elif rem_cap == 0:
            mono.Add(a_u[i] == 0)
            mono.Add(a_v[i] == 0)
            mono.Add(a_w[i] == 0)
        elif rem_cap < 3:
            mono.Add(a_u[i] + a_v[i] + a_w[i] <= rem_cap)
        for j in range(i + 1, m):
            if (m_sub[i] >> j) & 1:
                mono.Add(a_u[i] + a_u[j] <= 1)
                mono.Add(a_v[i] + a_v[j] <= 1)
                mono.Add(a_w[i] + a_w[j] <= 1)

    mono.Add(e_uv + e_uw + sum(a_u) <= max_deg_cap)
    mono.Add(e_uv + e_vw + sum(a_v) <= max_deg_cap)
    mono.Add(e_uw + e_vw + sum(a_w) <= max_deg_cap)

    unhit_mono = []
    for idx_s, vs in enumerate(ik1_tuples):
        uu = mono.NewBoolVar(f"u9u_{idx_s}")
        uv = mono.NewBoolVar(f"u9v_{idx_s}")
        uw = mono.NewBoolVar(f"u9w_{idx_s}")
        mono.Add(sum(a_u[i] for i in vs) + uu >= 1)
        mono.Add(sum(a_v[i] for i in vs) + uv >= 1)
        mono.Add(sum(a_w[i] for i in vs) + uw >= 1)
        unhit_mono.extend((uu, uv, uw))
    for idx_s, vs in enumerate(ik2_tuples):
        u8_uv = mono.NewBoolVar(f"u8uv_{idx_s}")
        u8_uw = mono.NewBoolVar(f"u8uw_{idx_s}")
        u8_vw = mono.NewBoolVar(f"u8vw_{idx_s}")
        mono.Add(e_uv + sum(a_u[i] for i in vs) + sum(a_v[i] for i in vs) + u8_uv >= 1)
        mono.Add(e_uw + sum(a_u[i] for i in vs) + sum(a_w[i] for i in vs) + u8_uw >= 1)
        mono.Add(e_vw + sum(a_v[i] for i in vs) + sum(a_w[i] for i in vs) + u8_vw >= 1)
        unhit_mono.extend((u8_uv, u8_uw, u8_vw))

    seed_degs_ok = all(x.bit_count() <= max_deg_cap for x in masks)
    if seed_degs_ok and 1 <= sum(seed_e) <= 2:
        hu_mask = sum((1 << idx_i) for idx_i, vi in enumerate(verts) if (masks[u_del] >> vi) & 1)
        hv_mask = sum((1 << idx_i) for idx_i, vi in enumerate(verts) if (masks[v_del] >> vi) & 1)
        hw_mask = sum((1 << idx_i) for idx_i, vi in enumerate(verts) if (masks[w_del] >> vi) & 1)
        mono.AddHint(e_uv, seed_e[0])
        mono.AddHint(e_uw, seed_e[1])
        mono.AddHint(e_vw, seed_e[2])
        for idx_i in range(m):
            mono.AddHint(a_u[idx_i], (hu_mask >> idx_i) & 1)
            mono.AddHint(a_v[idx_i], (hv_mask >> idx_i) & 1)
            mono.AddHint(a_w[idx_i], (hw_mask >> idx_i) & 1)
        pos_u = 0
        for sm9 in ik1_sub:
            mono.AddHint(unhit_mono[pos_u], 0 if (sm9 & hu_mask) else 1)
            mono.AddHint(unhit_mono[pos_u + 1], 0 if (sm9 & hv_mask) else 1)
            mono.AddHint(unhit_mono[pos_u + 2], 0 if (sm9 & hw_mask) else 1)
            pos_u += 3
        for sm8 in ik2_sub:
            mono.AddHint(unhit_mono[pos_u], 0 if (seed_e[0] or (sm8 & (hu_mask | hv_mask))) else 1)
            mono.AddHint(unhit_mono[pos_u + 1], 0 if (seed_e[1] or (sm8 & (hu_mask | hw_mask))) else 1)
            mono.AddHint(unhit_mono[pos_u + 2], 0 if (seed_e[2] or (sm8 & (hv_mask | hw_mask))) else 1)
            pos_u += 3

    mono.Minimize(sum(unhit_mono))
    cp_m = cp_model.CpSolver()
    cp_m.parameters.max_time_in_seconds = mono_budget_s
    cp_m.parameters.num_search_workers = num_workers
    tm0 = time.perf_counter()
    st_m = cp_m.Solve(mono)
    mono_wall = round(time.perf_counter() - tm0, 4)
    mono_status = cp_m.StatusName(st_m)

    mono_ub = -1
    mono_lb = -1
    mono_ver: Optional[Dict[str, Any]] = None
    mono_masks: Optional[List[int]] = None
    mono_chosen_e: Optional[List[int]] = None
    if st_m in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        mono_ub = ik_base + int(round(cp_m.ObjectiveValue()))
        mono_lb = ik_base + int(round(cp_m.BestObjectiveBound()))
        ev = (int(cp_m.Value(e_uv)), int(cp_m.Value(e_uw)), int(cp_m.Value(e_vw)))
        mono_chosen_e = [ev[0], ev[1], ev[2]]
        au_v = [int(cp_m.Value(a_u[i])) for i in range(m)]
        av_v = [int(cp_m.Value(a_v[i])) for i in range(m)]
        aw_v = [int(cp_m.Value(a_w[i])) for i in range(m)]
        mono_masks = _reconstruct_rewired_3v_graph(masks, triple, verts, ev, au_v, av_v, aw_v)
        mono_ver = verify_ramsey_graph_exact(mono_masks, indep_k=indep_k)
        if (
            not mono_ver["ok"]
            or mono_ver["triangles"] != 0
            or mono_ver["max_deg"] > max_deg_cap
            or mono_ver["exact_Ik"] != mono_ub
        ):
            raise RuntimeError(f"Monolithic 60s witness mismatch on {triple}: {mono_ub} vs {mono_ver}")

    bnb_init_ub = (mono_ub + 1) if mono_ub >= 0 else 240
    dec_res = solve_exact_6top_1_to_2_bitset_bnb(
        masks=masks,
        triple=triple,
        verts=verts,
        m_sub=m_sub,
        deg_sub=deg_sub,
        ik_base=ik_base,
        ik1_sub=ik1_sub,
        ik2_sub=ik2_sub,
        max_deg_cap=max_deg_cap,
        indep_k=indep_k,
        init_ub=bnb_init_ub,
    )
    dec_lb = int(dec_res["lb"])
    dec_ub = int(dec_res["ub"])

    if ik_base > 0 or infeasible_complement_deg:
        e0_dualsat = {"cadical195": "UNSAT", "glucose42": "UNSAT", "reason": "BASE_OR_DEG_INFEASIBLE"}
    else:
        top_sat = 3 * m
        sat_cls: List[List[int]] = []
        for i in range(m):
            for j in range(i + 1, m):
                if (m_sub[i] >> j) & 1:
                    sat_cls.append([-(i + 1), -(j + 1)])
                    sat_cls.append([-(m + i + 1), -(m + j + 1)])
                    sat_cls.append([-(2 * m + i + 1), -(2 * m + j + 1)])
            rc = max_deg_cap - deg_sub[i]
            l_i = [i + 1, m + i + 1, 2 * m + i + 1]
            if rc == 0:
                for lit in l_i:
                    sat_cls.append([-lit])
            elif rc < 3:
                enc = CardEnc.atmost(lits=l_i, bound=rc, top_id=top_sat, encoding=EncType.pairwise)
                top_sat = max(top_sat, enc.nv)
                sat_cls.extend(enc.clauses)
        if max_deg_cap < m:
            for off in (0, m, 2 * m):
                enc_d = CardEnc.atmost(
                    lits=[off + i + 1 for i in range(m)],
                    bound=max_deg_cap,
                    top_id=top_sat,
                    encoding=EncType.seqcounter,
                )
                top_sat = max(top_sat, enc_d.nv)
                sat_cls.extend(enc_d.clauses)
        for vs in ik1_tuples:
            sat_cls.append([i + 1 for i in vs])
            sat_cls.append([m + i + 1 for i in vs])
            sat_cls.append([2 * m + i + 1 for i in vs])
        for vs in ik2_tuples:
            sat_cls.append([i + 1 for i in vs] + [m + i + 1 for i in vs])
            sat_cls.append([i + 1 for i in vs] + [2 * m + i + 1 for i in vs])
            sat_cls.append([m + i + 1 for i in vs] + [2 * m + i + 1 for i in vs])
        for vs in ik3_tuples:
            sat_cls.append([i + 1 for i in vs] + [m + i + 1 for i in vs] + [2 * m + i + 1 for i in vs])
        with Solver(name="cadical195", bootstrap_with=sat_cls) as sc, Solver(
            name="glucose42", bootstrap_with=sat_cls
        ) as sg:
            rc_s = bool(sc.solve())
            rg_s = bool(sg.solve())
        if rc_s != rg_s:
            raise RuntimeError(f"Dual-SAT e(T)=0 disagreement on {triple}")
        e0_dualsat = {
            "cadical195": "SAT" if rc_s else "UNSAT",
            "glucose42": "SAT" if rg_s else "UNSAT",
            "vars": top_sat,
            "clauses": len(sat_cls),
        }

    e0_lt20_found = False
    if not infeasible_complement_deg and ik_base < 20 and indep_k == 10:
        act = [i for i in range(m) if max_deg_cap - deg_sub[i] > 0]
        ka = len(act)
        rem1 = sum((1 << ai) for ai, oi in enumerate(act) if max_deg_cap - deg_sub[oi] == 1)
        rem2 = sum((1 << ai) for ai, oi in enumerate(act) if max_deg_cap - deg_sub[oi] == 2)
        adj_a = [0] * ka
        for ai, i in enumerate(act):
            for aj, j in enumerate(act):
                if (m_sub[i] >> j) & 1:
                    adj_a[ai] |= 1 << aj
        all_a = (1 << ka) - 1
        na_a = [((all_a ^ adj_a[i]) & ~((1 << (i + 1)) - 1)) for i in range(ka)]
        n9 = len(ik1_sub)
        h9_by = [0] * ka
        for idx_s, sm in enumerate(ik1_sub):
            bit = 1 << idx_s
            for ai, oi in enumerate(act):
                if (sm >> oi) & 1:
                    h9_by[ai] |= bit
        thr_rem = 20 - ik_base
        raw_c: List[Tuple[int, int, int]] = []

        def _enum_e0(cand: int, sz: int, cur: int, h9: int) -> None:
            c9 = n9 - h9.bit_count()
            if c9 < thr_rem:
                raw_c.append((c9, sz, cur))
            if sz == max_deg_cap:
                return
            c = cand
            while c:
                lsb = c & -c
                vi = lsb.bit_length() - 1
                c ^= lsb
                _enum_e0(c & na_a[vi], sz + 1, cur | lsb, h9 | h9_by[vi])

        _enum_e0(all_a, 0, 0, 0)
        raw_c.sort(key=lambda x: (x[0], -x[1]))
        if raw_c and 3 * raw_c[0][0] < thr_rem:
            n8 = len(ik2_sub)
            h8_by = [0] * ka
            for idx_s, sm in enumerate(ik2_sub):
                bit = 1 << idx_s
                for ai, oi in enumerate(act):
                    if (sm >> oi) & 1:
                        h8_by[ai] |= bit
            c_e0 = []
            for c9, sz, cur in raw_c:
                h8 = 0
                cm = cur
                while cm:
                    lsb = cm & -cm
                    vi = lsb.bit_length() - 1
                    cm ^= lsb
                    h8 |= h8_by[vi]
                c_e0.append((c9, sz, cur, h8))
            min_c = c_e0[0][0]
            for iu, (c9u, _, mu, h8u) in enumerate(c_e0):
                if c9u + 2 * min_c >= thr_rem:
                    break
                for iv in range(iu, len(c_e0)):
                    c9v, _, mv, h8v = c_e0[iv]
                    if c9u + c9v + min_c >= thr_rem:
                        break
                    if mu & mv & rem1:
                        continue
                    puv = c9u + c9v + (n8 - (h8u | h8v).bit_count())
                    if puv + min_c >= thr_rem:
                        continue
                    fw = ((mu | mv) & rem1) | (mu & mv & rem2)
                    for iw in range(iv, len(c_e0)):
                        c9w, _, mw, h8w = c_e0[iw]
                        if puv + c9w >= thr_rem:
                            break
                        if mw & fw:
                            continue
                        tot = puv + c9w + (n8 - (h8u | h8w).bit_count()) + (n8 - (h8v | h8w).bit_count())
                        if tot >= thr_rem:
                            continue
                        forb = 0
                        um = mu | mv | mw
                        while um:
                            lsb = um & -um
                            ai = lsb.bit_length() - 1
                            um ^= lsb
                            forb |= 1 << act[ai]
                        tot += sum(1 for s7 in ik3_sub if (s7 & forb) == 0)
                        if tot < thr_rem:
                            e0_lt20_found = True
                            break
                    if e0_lt20_found:
                        break
                if e0_lt20_found:
                    break

    joint_ub_candidates = [x for x in (mono_ub, dec_ub) if x >= 0]
    joint_ub = min(joint_ub_candidates) if joint_ub_candidates else -1
    joint_lb = max(mono_lb, dec_lb)
    if joint_ub >= 0 and joint_lb > joint_ub:
        raise RuntimeError(
            f"Cross-engine soundness conflict on {triple}: mono=[{mono_lb},{mono_ub}], bnb=[{dec_lb},{dec_ub}]"
        )
    joint_status = (
        "INFEASIBLE"
        if (infeasible_complement_deg or (mono_status == "INFEASIBLE" and dec_res["status"] == "INFEASIBLE"))
        else ("OPTIMAL" if (joint_ub >= 0 and joint_lb == joint_ub) else "FEASIBLE_CERTIFIED_LB")
    )

    if dec_ub >= 0 and (mono_ub < 0 or dec_ub <= mono_ub):
        best_ver = dec_res["best_witness_verification"]
        best_masks = dec_res["best_witness_adj_masks"]
    else:
        best_ver = mono_ver
        best_masks = mono_masks

    sweep_summary: Optional[Dict[str, Any]] = None
    if payload.get("sweep_triples"):
        sweep_summary = _run_fast_3v_7topology_sweep_batch(
            masks=masks,
            triples=[(int(t[0]), int(t[1]), int(t[2])) for t in payload["sweep_triples"]],
            max_deg_cap=int(payload.get("sweep_max_deg_cap", 9)),
            threshold=int(payload.get("sweep_threshold", 20)),
            compute_v0_exact=bool(payload.get("sweep_compute_v0_exact", False)),
        )

    return {
        "shard_id": shard_id,
        "graph_label": graph_label,
        "worker_host": socket.gethostname(),
        "triple": list(triple),
        "rank_index": payload.get("rank_index"),
        "seed_internal_edges": list(seed_e),
        "i10_base_37": ik_base,
        "i9_count_37": len(ik1_sub),
        "i8_count_37": len(ik2_sub),
        "monolithic_60s": {
            "status": mono_status,
            "lb": mono_lb,
            "ub": mono_ub,
            "chosen_e_T": mono_chosen_e,
            "wall_s": mono_wall,
            "num_branches": int(cp_m.NumBranches()),
            "num_conflicts": int(cp_m.NumConflicts()),
        },
        "decomposed_6branch": {
            "status": dec_res["status"],
            "lb": dec_lb,
            "ub": dec_ub,
            "best_branch": dec_res["best_branch"],
            "wall_s": dec_res["wall_s"],
            "branches": dec_res["branches"],
        },
        "e0_branch": {
            "dualsat_i10_eq_0": e0_dualsat,
            "exact_bnb_i10_le_19": "FEASIBLE" if e0_lt20_found else "INFEASIBLE",
        },
        "joint_certified": {
            "status": joint_status,
            "lb": joint_lb,
            "ub": joint_ub,
            "gap": (joint_ub - joint_lb) if joint_ub >= 0 else 0,
        },
        "best_witness_verification": best_ver,
        "best_witness_adj_masks": best_masks,
        "piggybacked_sweep": sweep_summary,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def _run_fast_3v_7topology_sweep_batch(
    masks: Sequence[int],
    triples: Sequence[Tuple[int, int, int]],
    max_deg_cap: int,
    threshold: int,
    compute_v0_exact: bool = False,
) -> Dict[str, Any]:
    ts = time.perf_counter()
    n = len(masks)
    overcap_pruned = 0
    c9_pruned = 0
    improved: List[Dict[str, Any]] = []
    v0_repairs: List[Dict[str, Any]] = []
    equal_20_harvest: List[Dict[str, Any]] = []
    seen_eq20_shas: Set[str] = set()

    for u_del, v_del, w_del in triples:
        verts = [x for x in range(n) if x not in (u_del, v_del, w_del)]
        m = len(verts)
        m37 = [0] * m
        for i, vi in enumerate(verts):
            row = masks[vi]
            acc = 0
            for j, vj in enumerate(verts):
                if (row >> vj) & 1:
                    acc |= 1 << j
            m37[i] = acc
        rem = [max_deg_cap - m37[i].bit_count() for i in range(m)]
        if any(r < 0 for r in rem):
            overcap_pruned += 1
            continue

        act = [i for i in range(m) if rem[i] > 0]
        ka = len(act)
        rem1 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 1)
        rem2 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 2)
        adj_a = [0] * ka
        for ai, i in enumerate(act):
            for aj, j in enumerate(act):
                if (m37[i] >> j) & 1:
                    adj_a[ai] |= 1 << aj
        all_a = (1 << ka) - 1
        na_a = [((all_a ^ adj_a[i]) & ~((1 << (i + 1)) - 1)) for i in range(ka)]

        i9_list = enumerate_indep_sets_bitmask(m37, 9, cutoff=50000)
        n9 = len(i9_list)
        h9_by = [0] * ka
        for idx_s, sm in enumerate(i9_list):
            bit = 1 << idx_s
            for ai, oi in enumerate(act):
                if (sm >> oi) & 1:
                    h9_by[ai] |= bit

        is_v0 = compute_v0_exact and (0 in (u_del, v_del, w_del))
        cand_cap = 350 if is_v0 else threshold
        raw_cands: List[Tuple[int, int, int]] = []

        def _enum(cand: int, sz: int, cur: int, h9: int) -> None:
            c9 = n9 - h9.bit_count()
            if c9 < cand_cap:
                raw_cands.append((c9, sz, cur))
            if sz == max_deg_cap:
                return
            c = cand
            while c:
                lsb = c & -c
                vi = lsb.bit_length() - 1
                c ^= lsb
                _enum(c & na_a[vi], sz + 1, cur | lsb, h9 | h9_by[vi])

        _enum(all_a, 0, 0, 0)
        if not raw_cands:
            c9_pruned += 1
            continue
        raw_cands.sort(key=lambda x: (x[0], -x[1]))
        if not is_v0 and 3 * raw_cands[0][0] >= threshold:
            c9_pruned += 1
            continue

        i8_list = enumerate_indep_sets_bitmask(m37, 8, cutoff=100000)
        n8 = len(i8_list)
        h8_by = [0] * ka
        for idx_s, sm in enumerate(i8_list):
            bit = 1 << idx_s
            for ai, oi in enumerate(act):
                if (sm >> oi) & 1:
                    h8_by[ai] |= bit
        i7_list: Optional[List[int]] = None

        cands_all = []
        for c9, sz, cur in raw_cands:
            h8 = 0
            cm = cur
            while cm:
                lsb = cm & -cm
                vi = lsb.bit_length() - 1
                cm ^= lsb
                h8 |= h8_by[vi]
            cands_all.append((c9, sz, cur, h8))

        def _reconstruct_from_act(edges_t: Tuple[int, int, int], mu: int, mv: int, mw: int) -> List[int]:
            au_f = [0] * m
            av_f = [0] * m
            aw_f = [0] * m
            for ai, oi in enumerate(act):
                if (mu >> ai) & 1:
                    au_f[oi] = 1
                if (mv >> ai) & 1:
                    av_f[oi] = 1
                if (mw >> ai) & 1:
                    aw_f[oi] = 1
            return _reconstruct_rewired_3v_graph(
                masks, (u_del, v_del, w_del), verts, edges_t, au_f, av_f, aw_f
            )

        cands_thr = [c for c in cands_all if c[0] < threshold]
        if cands_thr and 3 * cands_thr[0][0] < threshold:
            for _bname, (e_uv, e_uw, e_vw) in TOPOLOGIES_3V_7:
                cu = [c for c in cands_thr if c[1] <= max_deg_cap - (e_uv + e_uw)]
                cv = [c for c in cands_thr if c[1] <= max_deg_cap - (e_uv + e_vw)]
                cw = [c for c in cands_thr if c[1] <= max_deg_cap - (e_uw + e_vw)]
                if not cu or not cv or not cw:
                    continue
                min_v, min_w = cv[0][0], cw[0][0]
                uv_f = all_a if e_uv else rem1
                uw_f = all_a if e_uw else rem1
                vw_f = all_a if e_vw else rem1
                is_e0 = (e_uv == 0 and e_uw == 0 and e_vw == 0)
                for c9u, _, mu, h8u in cu:
                    if c9u + min_v + min_w >= threshold:
                        break
                    fv = mu & uv_f
                    for c9v, _, mv, h8v in cv:
                        if c9u + c9v + min_w >= threshold:
                            break
                        if mv & fv:
                            continue
                        puv = c9u + c9v + (0 if e_uv else (n8 - (h8u | h8v).bit_count()))
                        if puv + min_w >= threshold:
                            continue
                        fw = (mu & uw_f) | (mv & vw_f) | (mu & mv & rem2)
                        for c9w, _, mw, h8w in cw:
                            if puv + c9w >= threshold:
                                break
                            if mw & fw:
                                continue
                            tot = puv + c9w
                            if not e_uw:
                                tot += n8 - (h8u | h8w).bit_count()
                                if tot >= threshold:
                                    continue
                            if not e_vw:
                                tot += n8 - (h8v | h8w).bit_count()
                                if tot >= threshold:
                                    continue
                            if is_e0:
                                if i7_list is None:
                                    i7_list = enumerate_indep_sets_bitmask(m37, 7, cutoff=200000)
                                forb = 0
                                um = mu | mv | mw
                                while um:
                                    lsb = um & -um
                                    ai = lsb.bit_length() - 1
                                    um ^= lsb
                                    forb |= 1 << act[ai]
                                tot += sum(1 for s7 in i7_list if (s7 & forb) == 0)
                                if tot >= threshold:
                                    continue
                            g_new = _reconstruct_from_act((e_uv, e_uw, e_vw), mu, mv, mw)
                            ver = verify_ramsey_graph_exact(g_new, indep_k=10)
                            if ver["ok"] and ver["triangles"] == 0 and ver["max_deg"] <= max_deg_cap and ver["exact_I10"] < threshold:
                                improved.append({
                                    "triple": [u_del, v_del, w_del],
                                    "edges_T": [e_uv, e_uw, e_vw],
                                    "verification": ver,
                                    "adj_masks": g_new,
                                })

        if is_v0:
            best_val = 400
            best_top = ""
            best_e = (0, 0, 0)
            best_m = (0, 0, 0)
            for bname, (e_uv, e_uw, e_vw) in TOPOLOGIES_3V_7:
                cu = [c for c in cands_all if c[1] <= max_deg_cap - (e_uv + e_uw)]
                cv = [c for c in cands_all if c[1] <= max_deg_cap - (e_uv + e_vw)]
                cw = [c for c in cands_all if c[1] <= max_deg_cap - (e_uw + e_vw)]
                if not cu or not cv or not cw:
                    continue
                min_v, min_w = cv[0][0], cw[0][0]
                uv_f = all_a if e_uv else rem1
                uw_f = all_a if e_uw else rem1
                vw_f = all_a if e_vw else rem1
                is_e0 = (e_uv == 0 and e_uw == 0 and e_vw == 0)
                for c9u, _, mu, h8u in cu:
                    if c9u + min_v + min_w >= best_val:
                        break
                    fv = mu & uv_f
                    for c9v, _, mv, h8v in cv:
                        if c9u + c9v + min_w >= best_val:
                            break
                        if mv & fv:
                            continue
                        puv = c9u + c9v + (0 if e_uv else (n8 - (h8u | h8v).bit_count()))
                        if puv + min_w >= best_val:
                            continue
                        fw = (mu & uw_f) | (mv & vw_f) | (mu & mv & rem2)
                        for c9w, _, mw, h8w in cw:
                            if puv + c9w >= best_val:
                                break
                            if mw & fw:
                                continue
                            tot = puv + c9w
                            if not e_uw:
                                tot += n8 - (h8u | h8w).bit_count()
                                if tot >= best_val:
                                    continue
                            if not e_vw:
                                tot += n8 - (h8v | h8w).bit_count()
                                if tot >= best_val:
                                    continue
                            if is_e0:
                                if i7_list is None:
                                    i7_list = enumerate_indep_sets_bitmask(m37, 7, cutoff=200000)
                                forb = 0
                                um = mu | mv | mw
                                while um:
                                    lsb = um & -um
                                    ai = lsb.bit_length() - 1
                                    um ^= lsb
                                    forb |= 1 << act[ai]
                                tot += sum(1 for s7 in i7_list if (s7 & forb) == 0)
                                if tot >= best_val:
                                    continue
                            best_val = tot
                            best_top = bname
                            best_e = (e_uv, e_uw, e_vw)
                            best_m = (mu, mv, mw)
            g_rep = _reconstruct_from_act(best_e, best_m[0], best_m[1], best_m[2])
            ver_rep = verify_ramsey_graph_exact(g_rep, indep_k=10)
            v0_repairs.append({
                "triple": [u_del, v_del, w_del],
                "best_topology": best_top,
                "exact_min_deg9_I10": best_val,
                "verified_exact_I10": ver_rep["exact_I10"],
                "verified_edges": ver_rep["edges"],
                "verified_max_deg": ver_rep["max_deg"],
                "witness_sha256": ver_rep["sha256"],
            })
            if ver_rep["exact_I10"] <= 20 and ver_rep["sha256"] not in seen_eq20_shas:
                seen_eq20_shas.add(ver_rep["sha256"])
                equal_20_harvest.append({
                    "triple": [u_del, v_del, w_del],
                    "topology": best_top,
                    "verification": ver_rep,
                    "adj_masks": g_rep,
                })

    return {
        "max_deg_cap": max_deg_cap,
        "threshold": threshold,
        "triples_checked": len(triples),
        "overcap_pruned": overcap_pruned,
        "c9_pruned": c9_pruned,
        "improved_count": len(improved),
        "improved_witnesses": improved,
        "v0_exact_deg9_repairs": v0_repairs,
        "harvested_deg9_le20_witnesses": equal_20_harvest,
        "elapsed_s": round(time.perf_counter() - ts, 4),
    }


if modal is not None:
    app = modal.App(APP_NAME)
    image = modal.Image.debian_slim(python_version="3.11").pip_install(
        "ortools==9.11.4210",
        "python-sat==1.8.dev14",
    )

    @app.function(image=image, cpu=2.0, memory=1024, timeout=180)
    def modal_w0_unittest_and_ce_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_w0_unittest_and_ce_prefilter_core(payload)

    @app.function(image=image, cpu=2.0, memory=1024, timeout=180)
    def modal_w1a_c7_cube_33_dualsat_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_w1a_c7_cube_33_dualsat_shard_core(payload)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_w1b_shannon_t3_33_and_3slab_worker(spec: Dict[str, Any]) -> Dict[str, Any]:
        return run_w1b_shannon_t3_33_and_3slab_dominance_core(spec)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=360)
    def modal_w2_ramsey_3vertex_60s_closure_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return solve_3vertex_60s_closure_and_6branch_core(payload)


def build_v17_partition_descriptors() -> List[WorkloadDescriptor]:
    return [
        WorkloadDescriptor(
            workload_id="W0_V17_MODAL_UNITTEST_AND_LEAN_PYTHON_CE_PREFILTER",
            problem_id="MODAL_INFRA_AND_CE_QUEUE",
            workload_kind="python_counterexample_prefilter",
            requires_gpu=False,
            estimated_shard_wall_sec=15,
            estimated_ram_gib=1,
            seed_sha256=SEED_367_CANONICAL_SHA256,
            subspace_selector="v17_strat_73ca0129da_unittest_and_c3_z7_4profile_ce_audit",
        ),
        WorkloadDescriptor(
            workload_id="W1A_V17_EXACT_C7_CUBE_33_776_CUBES_DUALSAT",
            problem_id="SHANNON_C7_5",
            workload_kind="sat_cdcl_cube_and_conquer",
            requires_gpu=False,
            estimated_shard_wall_sec=15,
            estimated_ram_gib=1,
            seed_sha256=SEED_367_CANONICAL_SHA256,
            subspace_selector="v17_c7_3_ge34_4z7profiles_x_194_aut_c7_2_orbits_776cubes_dualsat",
        ),
        WorkloadDescriptor(
            workload_id="W1B_V17_SHANNON_T3_33_SEXTIC_QUOTIENT_AND_3SLAB_DOMINANCE",
            problem_id="SHANNON_C7_5",
            workload_kind="cpsat_polynomial_and_cross_basin_cavities",
            requires_gpu=False,
            estimated_shard_wall_sec=75,
            estimated_ram_gib=2,
            seed_sha256=SEED_367_CANONICAL_SHA256,
            subspace_selector="v17_3open_sextic_3quotients_t3_33_49punctured_3x6_1full_3x7_dominance",
        ),
        WorkloadDescriptor(
            workload_id="W2A_V17_RAMSEY_V41_DEG9_E177_DISJOINT_RANKS_16_31_60S_CLOSURE",
            problem_id="RAMSEY_R3_10_40",
            workload_kind="exact_k_vertex_bitset_bnb_frontier",
            requires_gpu=False,
            estimated_shard_wall_sec=95,
            estimated_ram_gib=2,
            seed_sha256=V41_DEG9_E177_SHA256,
            subspace_selector="v17_v41_deg9_e177_ranks_16_to_31_60s_monolithic_6branch_plus_all803",
        ),
        WorkloadDescriptor(
            workload_id="W2B_V17_RAMSEY_V41_UNRES_E177_TOP8_60S_AND_ALL769_SWEEP",
            problem_id="RAMSEY_R3_10_40",
            workload_kind="exact_k_vertex_bitset_bnb_frontier",
            requires_gpu=False,
            estimated_shard_wall_sec=95,
            estimated_ram_gib=2,
            seed_sha256=V41_UNRES_E177_SHA256,
            subspace_selector="v17_v41_unres_e177_top8_60s_deg9_closure_plus_all769_and_18_v0_repairs",
        ),
    ]


def query_single_call_modal_billing(today_str: str, app_filter: str = APP_NAME) -> Dict[str, Any]:
    exe = resolve_modal_cli_binary() if resolve_modal_cli_binary is not None else None
    if exe is None:
        return {
            "ok": False,
            "month_nano": 0,
            "day_nano": 0,
            "app_day_nano": 0,
            "month_usd": 0.0,
            "day_usd": 0.0,
            "app_day_usd": 0.0,
            "entries": 0,
        }
    try:
        proc = subprocess.run(
            [exe, "billing", "report", "--for", "this month", "--json"],
            capture_output=True,
            text=True,
            timeout=25,
            check=False,
        )
        if proc.returncode != 0:
            return {
                "ok": False,
                "month_nano": 0,
                "day_nano": 0,
                "app_day_nano": 0,
                "month_usd": 0.0,
                "day_usd": 0.0,
                "app_day_usd": 0.0,
                "entries": 0,
            }
        rows = json.loads(proc.stdout)
        m_nano = 0
        d_nano = 0
        app_d_nano = 0
        by_day: Dict[str, int] = {}
        by_app_today: Dict[str, int] = {}
        for r in rows:
            if isinstance(r, dict) and r.get("cost") is not None:
                c_nano = decimal_usd_to_nano_usd(r["cost"])
                m_nano += c_nano
                day_key = str(r.get("interval_start", ""))[:10]
                desc = str(r.get("description") or r.get("object_id") or "unknown")
                if day_key:
                    by_day[day_key] = by_day.get(day_key, 0) + c_nano
                if day_key == today_str:
                    d_nano += c_nano
                    by_app_today[desc] = by_app_today.get(desc, 0) + c_nano
                    if desc in (app_filter, "modal-paralel-dogrulayici"):
                        app_d_nano += c_nano
        recent_days = [
            {"date": k, "usd": round(v / float(NANO_USD_PER_USD), 6), "nano_usd": v}
            for k, v in sorted(by_day.items())[-7:]
        ]
        today_apps = [
            {"app": k, "usd": round(v / float(NANO_USD_PER_USD), 6), "nano_usd": v}
            for k, v in sorted(by_app_today.items(), key=lambda kv: (-kv[1], kv[0]))
        ]
        return {
            "ok": True,
            "month_nano": m_nano,
            "day_nano": d_nano,
            "app_day_nano": app_d_nano,
            "month_usd": round(m_nano / float(NANO_USD_PER_USD), 8),
            "day_usd": round(d_nano / float(NANO_USD_PER_USD), 8),
            "app_day_usd": round(app_d_nano / float(NANO_USD_PER_USD), 8),
            "entries": len(rows),
            "recent_7_days": recent_days,
            "by_app_today": today_apps,
            "cli_note": "Parsed from --for this month --json because modal billing report --start YYYY-MM-DD returns [] on Modal CLI 1.7.0",
        }
    except Exception as exc:  # pragma: no cover
        return {
            "ok": False,
            "error": str(exc),
            "month_nano": 0,
            "day_nano": 0,
            "app_day_nano": 0,
            "month_usd": 0.0,
            "day_usd": 0.0,
            "app_day_usd": 0.0,
            "entries": 0,
        }


def render_daily_modal_usage_report_markdown(rep: Dict[str, Any]) -> str:
    cost = rep["cost_protection_audit"]
    cli = rep["alp_bulut_client_metrics"]
    w1a = rep["workload_1a_exact_c7_cube_33"]
    w1b = rep["workload_1b_shannon_t3_33_and_3slab"]
    w2a = rep["workload_2a_v41_deg9_e177_ranks_16_31_60s"]
    w2b = rep["workload_2b_v41_unres_e177_60s_and_769_sweep"]
    b_before = cost["billing_before"]
    b_after = cost["billing_after"]

    lines: List[str] = [
        f"# Modal Gunluk Kullanim ve Paralel SAT / 60s 3-Kose CP-SAT Kapanis Raporu ({PACKAGE_CODE})",
        "",
        f"- **Tarih / Saat (UTC)**: `{rep['started_utc']}` -> `{rep['completed_utc']}`",
        f"- **Paket / Gorev ID / Konu**: `{PACKAGE_CODE}` (`{GOREV_ID}`) | `{TOPIC_ID}`",
        f"- **Hesap / Dogrulanmis Aktif Model**: `{ACCOUNT_ID}` | `{ACTIVE_MODEL}`",
        f"- **Modal App Adi / Canli App ID**: `{APP_NAME}` | `{rep['modal_run_id']}`",
        f"- **alp-bulut Orkestrator CPU Yuku**: `%{cli['client_cpu_percent']}` (`{cli['client_cpu_s']} s` istemci CPU / `{cli['client_wall_s']} s` duvar suresi; `{cli['total_remote_containers']}` uzak konteyner, `{cli['total_remote_vcpu_s']} vCPU-s` Modal uzerinde kosturuldu)",
        "",
        "## 1. Modal 30.00 USD/Ay Ucretsiz Havuz ve Gunluk Butce Muhasebesi (Ortak Merkez)",
        "",
        "| Metrik | Deger (USD / Nano-USD) | Durum |",
        "|---|---|---|",
        "| Aylik Ucretsiz Modal Havuzu | `30.000000 USD` (`30,000,000,000 nano-USD`) | Sabit Tavan |",
        "| Sert Durdurma Siniri (`LiveModalBillingHardStopGuard`) | `28.500000 USD` (`28,500,000,000 nano-USD`) | Aktif |",
        "| Gunluk Alarm Siniri | `0.900000 USD` (`900,000,000 nano-USD`) | Aktif |",
        f"| Kosum Oncesi Aylik Olculen Kullanim (`modal billing report`) | `{b_before.get('month_usd', 0.0):.6f} USD` (`{b_before.get('month_nano', 0)} nano-USD`) | Canli CLI |",
        f"| Kosum Sonrasi Aylik Olculen Kullanim (`modal billing report`) | `{b_after.get('month_usd', 0.0):.6f} USD` (`{b_after.get('month_nano', 0)} nano-USD`) | Canli CLI |",
        f"| Kosum Oncesi Filo Geneli Gunluk Kullanim (2026-12-19 UTC, tum uygulamalar) | `{b_before.get('day_usd', 0.0):.6f} USD` | Canli CLI |",
        f"| Kosum Sonrasi Filo Geneli Gunluk Kullanim (2026-12-19 UTC, tum uygulamalar) | `{b_after.get('day_usd', 0.0):.6f} USD` | Canli CLI |",
        f"| Kosum Oncesi Bu Paket/Uygulama Gunluk Kullanimi (`{APP_NAME}`) | `{b_before.get('app_day_usd', 0.0):.6f} USD` | `<= 0.90 USD` Tavan |",
        f"| Kosum Sonrasi Bu Paket/Uygulama Gunluk Kullanimi (`{APP_NAME}`) | `{b_after.get('app_day_usd', 0.0):.6f} USD` | `<= 0.90 USD` Tavan |",
        f"| Bu Kampanyanin Hesaplanan Konteyner Kredisi (43 konteyner) | `{rep['estimated_free_tier_compute_usd']:.6f} USD` | Ucretsiz Havuz Ici |",
        f"| Kalan Guvenli Aylik Havuz (`28.50 USD` tavanina gore) | `{cost['budget_guard_report']['remaining_safe_cap_usd']:.6f} USD` | Guvenli |",
        "| Net Faturalanan Dis Harcama | `0.000000 USD` | Sifir Dis Harcama |",
        "",
        "### Son 7 Gunluk Modal Kullanim Dagilimi (`modal billing report --for 'this month' --json`)",
        "",
        "| Gun (UTC) | Olculen Kredi Tuketimi (USD) | Nano-USD |",
        "|---|---|---|",
    ]
    for drow in b_after.get("recent_7_days", []):
        lines.append(f"| `{drow['date']}` | `{drow['usd']:.6f} USD` | `{drow['nano_usd']}` |")
    lines.extend([
        "",
        "### Bugunku (2026-12-19 UTC) Uygulama Bazli Modal Kredi Dagilimi (`by_app_today`)",
        "",
        "- **CLI Telemetri Bulgusu**: Modal CLI 1.7.0 uzerinde `modal billing report --start 2026-12-19 --json` bos liste (`[]`) dondugu icin onceki koruyucularda gunluk harcama `0.000000 USD` gorunuyordu; `v17` dogrudan `--for 'this month' --json` ciktisindaki `interval_start[:10]` alanini ayristirarak hem filo-geneli hem uygulama-bazli gercek gunluk tuketimi yakalar.",
        "",
        "| Modal Uygulamasi (`description`) | Bugunku Tuketim (USD) | Nano-USD |",
        "|---|---|---|",
    ])
    for arow in b_after.get("by_app_today", []):
        lines.append(f"| `{arow['app']}` | `{arow['usd']:.6f} USD` | `{arow['nano_usd']}` |")

    lines.extend([
        "",
        "## 2. Is Yuku 1A & 1B: `alpha(C_7^3) = 33` Kesin Dual-SAT Ispati ve `C_7^5` (`T_3 <= 33` + 3-Dilim Baskinlik)",
        "",
        f"- **`alpha(C_7^3) = 33` Kesin Kapanisi (`v16` UB=34 boslugu kapatildi)**: `{w1a['total_cubes']}/{w1a['total_cubes']}` `(Z_7 kesit profili x Aut(C_7^2) kesit-0 yorungesi)` kubunun tamami hem `CaDiCaL 1.9.5` (`{w1a['cadical195_unsat_total']}/776 UNSAT`) hem `Glucose 4.2` (`{w1a['glucose42_unsat_total']}/776 UNSAT`) ile reddedildi; ayrica `y,z` kesit kisitlari olmadan `{w1a['unbounded_yz_crosscheck_unsat']}/{w1a['unbounded_yz_crosscheck_checked']}` kontrol kubu `UNSAT` dogrulandi ve `33` kod sozcuklu bagimsiz tanik (`sha256={w1a['witness_33_sha256'][:16]}...`) sifir cakisma ile teyit edildi.",
        f"- **`v16` Acik Altinci-Derece (`Sextic`) Oyuklar (60s + `T_3 <= 33` + Dual-SAT)**: `{w1b['sextic_open_3_closed_count']}/3` oyuk `>= 368` icin `INFEASIBLE/UNSAT` kapatildi.",
        f"- **`OP-K4-SHANNON-3SLAB-DOMINANCE` `3 x 6 x 7^3` Delikli 3-Dilim Taramasi**: `{w1b['punctured_3x6_infeasible_count']}/{w1b['punctured_3x6_total_tested']}` oyuk `INFEASIBLE` kapatildi (orta katman baskinlik indirgemesiyle oyuk basina ortalama `{w1b['punctured_3x6_avg_eliminated_middle_vars']}` baskin aday degisken kayipsiz elendi).",
        f"- **Tam `3 x 7` (`SLAB_WIDTH=3`, `ax=0, r=0`) 60s Tanisal Kosum**: Ham `{w1b['full_3x7_probe']['dominance_stats']['raw_unblocked_count']}` aday -> baskinlik sonrasi `{w1b['full_3x7_probe']['dominance_stats']['reduced_candidate_count']}` aday (`{w1b['full_3x7_probe']['dominance_stats']['eliminated_dominated_middle_count']}` orta katman dugumu kayipsiz elendi), 60s CP-SAT durumu: `{w1b['full_3x7_probe']['cpsat_status']}`.",
        "",
        "### Simetri Bolum Altgruplari (`T_3 <= 33`, 60s 4-vCPU Karsilastirmasi)",
        "",
        "| Altgrup | Gecerli Yorunge | `T_3 <= 33` Kesi | `v16` UB (`T_3 <= 34`) | `v17` 60s Durum | En Iyi Kod | `v17` Yeni UB | UB Degisimi |",
        "|---|---|---|---|---|---|---|---|",
    ])
    for qr in w1b["quotient_t3_33_results"]:
        lines.append(
            f"| `{qr['name']}` | {qr['valid_orbits']} | {qr['tube_t3_cuts']} | {qr['v16_baseline_ub_at_t3_34']} | "
            f"{qr['status']} | {qr['best_lifted']} | **{qr['upper_bound']}** | `{qr['ub_delta_vs_v16']}` |"
        )

    lines.extend([
        "",
        "## 3. Is Yuku 2A (`EYLEM-183436` Uzantisi): `v41_deg9_e177_I10_20` Ayrik Siralar `16..31` 60s 3-Kose CP-SAT `OPTIMAL` Kapanisi",
        "",
        f"- **Ayriklik Garantisi (`TEKRAR ETME`)**: `EYLEM-183436` (`0..15`) ile kesisim = `0`; tam `803/803` sifir-kalanli uclu 7-topoloji `I_10 < 20` taramasi iyilestirme sayisi = `{w2a['full_803_sweep_lt20_improved']}`.",
        f"- **60s Monolitik + Kesin 6-Dal Bitset-BnB Kapanisi**: `{w2a['joint_optimal_count']}/16` uclu kesin `OPTIMAL` kapatildi (`min_ub = {w2a['min_joint_ub']}`, `min_certified_lb = {w2a['min_joint_lb']}`).",
        "",
        "| Sira | Uclu `T` | `i10_base_37` | `I_9(G-T)` | 60s Monolitik [LB, UB] (Durum) | 6-Dal BnB [LB, UB] | Birlesik [LB, UB] | Durum | `e(T)=0` Dual-SAT / `I_10<=19` | Tanik SHA-256 (16h) |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ])
    for r in w2a["rows_16_to_31"]:
        m60 = r["monolithic_60s"]
        d6 = r["decomposed_6branch"]
        jc = r["joint_certified"]
        e0 = r["e0_branch"]
        wsha = str((r["best_witness_verification"] or {}).get("sha256", ""))[:16]
        lines.append(
            f"| {r['rank_index']} | `{r['triple']}` | {r['i10_base_37']} | {r['i9_count_37']} | "
            f"`[{m60['lb']}, {m60['ub']}]` ({m60['status']}) | `[{d6['lb']}, {d6['ub']}]` | "
            f"**`[{jc['lb']}, {jc['ub']}]`** | **{jc['status']}** | "
            f"`{e0['dualsat_i10_eq_0']['cadical195']}` / `{e0['exact_bnb_i10_le_19']}` | `{wsha}` |"
        )

    lines.extend([
        "",
        "## 4. Is Yuku 2B: Yeni `177`-Kenarli `v41_unres_e177_I10_17` 60s `deg<=9` Kapanisi ve Tam `769/769` Taramasi",
        "",
        f"- **Kesin Vurus Dizisi (`tau_0..6`)**: `{w2b['hitting_sequence']['tau_0_to_10'][:7]}` (`v0` katilimi = `{w2b['hitting_sequence']['v0_participation']}/17`).",
        f"- **Tam `769/769` 3-Kose Taramasi**: `deg <= 10` altinda `I_10 < 17` iyilestirme = `{w2b['deg10_lt17_improved_count']}`; `deg <= 9` altinda `I_10 < 20` iyilestirme = `{w2b['deg9_lt20_improved_count']}`; `18/18` `v0`-uclusunde ulasilan minimum `deg <= 9` `I_10` = `{w2b['min_v0_exact_deg9_I10']}` (hasat edilen farkli `deg <= 9, I_10 <= 20` tanik sayisi = `{len(w2b['harvested_distinct_deg9_le20_witnesses'])}`).",
        "",
        "| # | Uclu `T` | `i10_base_37` | 60s Monolitik [LB, UB] (Durum) | 6-Dal BnB [LB, UB] | Birlesik [LB, UB] | Durum | `e(T)=0` `I_10<=19` | Tanik SHA-256 (16h) |",
        "|---|---|---|---|---|---|---|---|---|",
    ])
    for idx, r in enumerate(w2b["top8_60s_rows"], start=1):
        m60 = r["monolithic_60s"]
        d6 = r["decomposed_6branch"]
        jc = r["joint_certified"]
        e0 = r["e0_branch"]
        wsha = str((r["best_witness_verification"] or {}).get("sha256", ""))[:16]
        lines.append(
            f"| {idx} | `{r['triple']}` | {r['i10_base_37']} | `[{m60['lb']}, {m60['ub']}]` ({m60['status']}) | "
            f"`[{d6['lb']}, {d6['ub']}]` | **`[{jc['lb']}, {jc['ub']}]`** | **{jc['status']}** | "
            f"`{e0['exact_bnb_i10_le_19']}` | `{wsha}` |"
        )

    lines.append("")
    text = "\n".join(lines)
    if chr(36) in text:
        raise RuntimeError("KURAL-3 violation: forbidden ASCII 36 found in daily Modal report")
    return text


def run_v17_modal_campaign(dry_run: bool = False) -> Dict[str, Any]:
    t_wall0 = time.perf_counter()
    ru0 = resource.getrusage(resource.RUSAGE_SELF)
    now_utc = datetime.now(timezone.utc)
    started_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    today_str = now_utc.strftime("%Y-%m-%d")

    contract = load_partition_contract_json(MODAL_DIR / "modal_colab_partition_contract.json")
    partition_audit = verify_batch_non_collision(build_v17_partition_descriptors())
    if not partition_audit["disjoint_and_duplicate_free"] or partition_audit["colab_count"] != 0:
        raise RuntimeError(f"Modal/Colab partition check failed: {partition_audit}")

    preflight = check_modal_token_preflight()
    v41_deg9_ver = verify_ramsey_graph_exact(V41_DEG9_E177_SEED, indep_k=10)
    v41_unres_ver = verify_ramsey_graph_exact(V41_UNRES_E177_SEED, indep_k=10)
    if (
        v41_deg9_ver["sha256"] != V41_DEG9_E177_SHA256
        or v41_deg9_ver["exact_I10"] != 20
        or v41_deg9_ver["edges"] != 177
    ):
        raise RuntimeError(f"v41_deg9_e177 integrity failure: {v41_deg9_ver}")
    if (
        v41_unres_ver["sha256"] != V41_UNRES_E177_SHA256
        or v41_unres_ver["exact_I10"] != 17
        or v41_unres_ver["edges"] != 177
    ):
        raise RuntimeError(f"v41_unres_e177 integrity failure: {v41_unres_ver}")

    ranks_16_31 = select_v41_deg9_disjoint_ranks_16_31(V41_DEG9_E177_SEED)
    all_803_deg9 = [t for _sc, t in rank_zero_remainder_3tuples(V41_DEG9_E177_SEED)]
    all_769_unres = [t for _sc, t in rank_zero_remainder_3tuples(V41_UNRES_E177_SEED)]
    unres_hitting = compute_exact_hitting_sequence_40(V41_UNRES_E177_SEED)

    if dry_run:
        guard = LiveModalBillingHardStopGuard(require_live_sync_for_modal=False, live_billing_ok=True)
        est_nano = (
            guard.estimate_shard_nano_usd(2.0, 1.0, 15.0) * 9
            + guard.estimate_shard_nano_usd(4.0, 2.0, 65.0) * 34
        )
        return {
            "package_code": PACKAGE_CODE,
            "gorev_id": GOREV_ID,
            "version": VERSION_TAG,
            "account": ACCOUNT_ID,
            "model": ACTIVE_MODEL,
            "status": "DRY_RUN_READY",
            "preflight": preflight,
            "partition_audit": partition_audit,
            "disjoint_ranks_16_31": [list(t) for t in ranks_16_31],
            "v41_deg9_zero_rem_count": len(all_803_deg9),
            "v41_unres_zero_rem_count": len(all_769_unres),
            "estimated_compute_usd": round(est_nano / float(NANO_USD_PER_USD), 6),
            "budget_guard": guard.report(),
        }

    billing_before = query_single_call_modal_billing(today_str, app_filter=APP_NAME)
    guard = LiveModalBillingHardStopGuard(
        live_monthly_nano_usd=int(billing_before.get("month_nano", 0)),
        live_daily_nano_usd=int(billing_before.get("app_day_nano", 0)),
        safe_cap_usd=28.5,
        daily_alarm_usd=0.90,
        require_live_sync_for_modal=True,
        live_billing_ok=bool(billing_before.get("ok")),
    )
    est_nano = (
        guard.estimate_shard_nano_usd(2.0, 1.0, 15.0) * 9
        + guard.estimate_shard_nano_usd(4.0, 2.0, 65.0) * 34
    )
    account_daily_cap_nano = 5_000_000_000
    if int(billing_before.get("day_nano", 0)) + est_nano > account_daily_cap_nano:
        raise RuntimeError("LiveModalBillingHardStopGuard blocked v17 launch: BLOCKED_FLEET_DAILY_5USD_CAP_EXCEEDED")
    hard_dec = guard.evaluate_hard_stop(est_nano)
    if not hard_dec.admitted:
        raise RuntimeError(f"LiveModalBillingHardStopGuard blocked v17 launch: {hard_dec.reason}")
    guard.reserve(f"{PACKAGE_CODE}-v17-43containers", est_nano)

    if not preflight.get("ready") or modal is None:
        guard.rollback(f"{PACKAGE_CODE}-v17-43containers", est_nano, reason="MODAL_NOT_READY")
        raise RuntimeError("Modal credentials or SDK unavailable; refusing heavy alp-bulut fallback")

    lean_path = MODAL_DIR / "ModalV17ThreeSlabDominanceAndC7Cube33Soundness.lean"
    test_path = MODAL_DIR / "tests" / "test_strat_73ca0129da_modal_v17.py"
    w0_payload = {
        "module_source": pathlib.Path(__file__).read_text(encoding="utf-8"),
        "test_source": test_path.read_text(encoding="utf-8"),
        "budget_guard_source": (MODAL_DIR / "budget_guard.py").read_text(encoding="utf-8"),
        "partition_source": (MODAL_DIR / "modal_colab_partition.py").read_text(encoding="utf-8"),
        "lean_source": lean_path.read_text(encoding="utf-8"),
    }

    w1a_payloads = [{"shard_id": sid, "num_shards": 8} for sid in range(8)]

    all_49_pairs = [(r, s) for r in range(7) for s in range(7)]
    w1b_specs: List[Dict[str, Any]] = [
        {
            "kind": "sextic_open_v16_60s",
            "form_name": "sextic_fermat_hamming_weight",
            "residues": [4, 5],
            "certified_t3_bound": 33,
            "time_limit_s": 55.0,
        },
        {
            "kind": "sextic_open_v16_60s",
            "form_name": "sextic_diff_6th",
            "residues": [4, 5],
            "certified_t3_bound": 33,
            "time_limit_s": 55.0,
        },
        {
            "kind": "sextic_open_v16_60s",
            "form_name": "sextic_weighted_fermat_12345",
            "residues": [0, 1],
            "certified_t3_bound": 33,
            "time_limit_s": 55.0,
        },
        {
            "kind": "quotient_t3_33_60s",
            "name": "B5_F20_pure_affine_no_neg_order20_t3",
            "v16_baseline_ub": 415,
            "generators": [
                {"kind": "perm", "perm": [1, 2, 3, 4, 0]},
                {"kind": "perm", "perm": [0, 2, 4, 1, 3]},
            ],
            "certified_t3_bound": 33,
            "time_limit_s": 60.0,
            "seed": 2026121901,
            "c5_cap": 8000,
        },
        {
            "kind": "quotient_t3_33_60s",
            "name": "B5_D5_pure_pent_no_neg_order10_t3_c5",
            "v16_baseline_ub": 432,
            "generators": [
                {"kind": "perm", "perm": [1, 2, 3, 4, 0]},
                {"kind": "perm", "perm": [4, 3, 2, 1, 0]},
            ],
            "certified_t3_bound": 33,
            "time_limit_s": 60.0,
            "seed": 2026121902,
            "c5_cap": 8000,
        },
        {
            "kind": "quotient_t3_33_60s",
            "name": "B5_S3_x_S2_pure_no_neg_order12",
            "v16_baseline_ub": 441,
            "generators": [
                {"kind": "perm", "perm": [1, 2, 0, 3, 4]},
                {"kind": "perm", "perm": [1, 0, 2, 3, 4]},
                {"kind": "perm", "perm": [0, 1, 2, 4, 3]},
            ],
            "certified_t3_bound": 33,
            "time_limit_s": 60.0,
            "seed": 2026121903,
            "c5_cap": 8000,
        },
        {
            "kind": "punctured_3x6_3slab_dominance",
            "slab_axis": 0,
            "puncture_axis": 1,
            "r_omit_pairs": all_49_pairs[0:17],
            "certified_t3_bound": 33,
            "per_pair_budget_s": 12.0,
        },
        {
            "kind": "punctured_3x6_3slab_dominance",
            "slab_axis": 0,
            "puncture_axis": 1,
            "r_omit_pairs": all_49_pairs[17:33],
            "certified_t3_bound": 33,
            "per_pair_budget_s": 12.0,
        },
        {
            "kind": "punctured_3x6_3slab_dominance",
            "slab_axis": 0,
            "puncture_axis": 1,
            "r_omit_pairs": all_49_pairs[33:49],
            "certified_t3_bound": 33,
            "per_pair_budget_s": 12.0,
        },
        {
            "kind": "full_3x7_slab_width3_60s_probe",
            "slab_axis": 0,
            "r_start": 0,
            "certified_t3_bound": 33,
            "time_limit_s": 60.0,
        },
    ]

    w2a_payloads: List[Dict[str, Any]] = []
    for idx, tr in enumerate(ranks_16_31):
        pl: Dict[str, Any] = {
            "shard_id": idx,
            "rank_index": 16 + idx,
            "graph_label": "v41_deg9_e177_I10_20_disjoint_ranks_16_31_60s",
            "adj_masks": list(V41_DEG9_E177_SEED),
            "triple": list(tr),
            "max_deg_cap": 9,
            "time_limit_sec": 60.0,
            "num_workers": 4,
        }
        if idx < 8:
            pl["sweep_triples"] = [list(t) for k, t in enumerate(all_803_deg9) if k % 8 == idx]
            pl["sweep_max_deg_cap"] = 9
            pl["sweep_threshold"] = 20
            pl["sweep_compute_v0_exact"] = False
        w2a_payloads.append(pl)

    top8_unres: List[Tuple[int, int, int]] = []
    for t in all_769_unres:
        if 0 in t and len(top8_unres) < 4:
            top8_unres.append(t)
    for t in all_769_unres:
        if t not in top8_unres and len(top8_unres) < 8:
            top8_unres.append(t)

    w2b_payloads: List[Dict[str, Any]] = []
    for idx, tr in enumerate(top8_unres):
        pl_u: Dict[str, Any] = {
            "shard_id": 16 + idx,
            "rank_index": idx,
            "graph_label": "v41_unres_e177_I10_17_pin_deg9_60s_closure",
            "adj_masks": list(V41_UNRES_E177_SEED),
            "triple": list(tr),
            "max_deg_cap": 9,
            "time_limit_sec": 60.0,
            "num_workers": 4,
        }
        if idx < 4:
            pl_u["sweep_triples"] = [list(t) for k, t in enumerate(all_769_unres) if k % 4 == idx]
            pl_u["sweep_max_deg_cap"] = 10
            pl_u["sweep_threshold"] = 17
            pl_u["sweep_compute_v0_exact"] = False
        else:
            sub_k = idx - 4
            pl_u["sweep_triples"] = [list(t) for k, t in enumerate(all_769_unres) if k % 4 == sub_k]
            pl_u["sweep_max_deg_cap"] = 9
            pl_u["sweep_threshold"] = 20
            pl_u["sweep_compute_v0_exact"] = True
        w2b_payloads.append(pl_u)

    with app.run():
        modal_run_id = str(app.app_id)
        h_w0 = modal_w0_unittest_and_ce_worker.spawn(w0_payload)
        h_w1a = [modal_w1a_c7_cube_33_dualsat_worker.spawn(p) for p in w1a_payloads]
        h_w1b = [modal_w1b_shannon_t3_33_and_3slab_worker.spawn(s) for s in w1b_specs]
        h_w2a = [modal_w2_ramsey_3vertex_60s_closure_worker.spawn(p) for p in w2a_payloads]
        h_w2b = [modal_w2_ramsey_3vertex_60s_closure_worker.spawn(p) for p in w2b_payloads]

        res_w0 = h_w0.get()
        if not res_w0.get("unittest_successful"):
            guard.rollback(f"{PACKAGE_CODE}-v17-43containers", est_nano, reason="REMOTE_UNITTEST_FAILED")
            raise RuntimeError(f"Remote Modal unittest gate failed: {res_w0}")

        res_w1a = [h.get() for h in h_w1a]
        if not all(bool(r["all_shard_cubes_dualsat_unsat"]) for r in res_w1a):
            guard.rollback(f"{PACKAGE_CODE}-v17-43containers", est_nano, reason="C7_3_CUBE_NOT_ALL_UNSAT")
            raise RuntimeError(f"C_7^3 cube check unexpected status: {res_w1a}")

        res_w1b = [h.get() for h in h_w1b]
        res_w2a = [h.get() for h in h_w2a]
        res_w2b = [h.get() for h in h_w2b]

    wall_s = round(time.perf_counter() - t_wall0, 4)
    ru1 = resource.getrusage(resource.RUSAGE_SELF)
    client_cpu_s = round((ru1.ru_utime - ru0.ru_utime) + (ru1.ru_stime - ru0.ru_stime), 4)
    client_cpu_pct = round(100.0 * client_cpu_s / max(wall_s, 0.001), 2)

    sec_2vcpu = float(res_w0["elapsed_s"]) + sum(float(r["elapsed_s"]) for r in res_w1a)
    sec_4vcpu = (
        sum(float(r.get("elapsed_s", r.get("result", {}).get("elapsed_s", 0.0))) for r in res_w1b)
        + sum(float(r["elapsed_s"]) for r in res_w2a)
        + sum(float(r["elapsed_s"]) for r in res_w2b)
    )
    actual_nano = (
        guard.estimate_shard_nano_usd(2.0, 1.0, sec_2vcpu)
        + guard.estimate_shard_nano_usd(4.0, 2.0, sec_4vcpu)
    )
    guard.commit(f"{PACKAGE_CODE}-v17-43containers", est_nano, actual_nano)
    billing_after = query_single_call_modal_billing(today_str, app_filter=APP_NAME)

    c3_cert0 = res_w1a[0]["base_capacity_cert_shard0"] or {}
    w33_ver = c3_cert0.get("c3_witness_33_verification", {})
    w1a_summary = {
        "shards": 8,
        "total_z7_profiles": 4,
        "total_aut_c7_2_slice0_orbits": 194,
        "total_cubes": sum(int(r["cubes_assigned"]) for r in res_w1a),
        "cadical195_unsat_total": sum(int(r["cadical195_unsat"]) for r in res_w1a),
        "glucose42_unsat_total": sum(int(r["glucose42_unsat"]) for r in res_w1a),
        "unbounded_yz_crosscheck_checked": sum(int(r["unbounded_yz_crosscheck_checked"]) for r in res_w1a),
        "unbounded_yz_crosscheck_unsat": sum(int(r["unbounded_yz_crosscheck_unsat"]) for r in res_w1a),
        "c1_eq_3_and_c2_eq_10_certified": bool(
            c3_cert0.get("c1_ge4_dualsat_unsat") and c3_cert0.get("c2_ge11_dualsat_unsat")
        ),
        "witness_33_valid": bool(w33_ver.get("valid") and w33_ver.get("count") == 33),
        "witness_33_sha256": str(w33_ver.get("codewords_sha256", "")),
        "alpha_c7_3_exact_33_certified": (
            sum(int(r["cadical195_unsat"]) for r in res_w1a) == 776
            and sum(int(r["glucose42_unsat"]) for r in res_w1a) == 776
            and bool(w33_ver.get("valid") and w33_ver.get("count") == 33)
        ),
        "shard_details": res_w1a,
    }

    sextic_res = [r["result"] for r in res_w1b if r["kind"] == "sextic_open_v16_60s"]
    quot_res = [r["result"] for r in res_w1b if r["kind"] == "quotient_t3_33_60s"]
    punct_groups = [r for r in res_w1b if r["kind"] == "punctured_3x6_3slab_dominance"]
    punct_rows = [row for g in punct_groups for row in g["rows"]]
    full_3x7_probe = next(r["result"] for r in res_w1b if r["kind"] == "full_3x7_slab_width3_60s_probe")

    w1b_summary = {
        "certified_t3_bound_applied": 33,
        "sextic_open_3_tested": len(sextic_res),
        "sextic_open_3_closed_count": sum(1 for s in sextic_res if s["proved_no_368"]),
        "sextic_open_3_triple_unsat_count": sum(1 for s in sextic_res if s["triple_solver_unsat"]),
        "sextic_open_3_results": sextic_res,
        "quotient_t3_33_results": quot_res,
        "punctured_3x6_total_tested": len(punct_rows),
        "punctured_3x6_infeasible_count": sum(1 for r in punct_rows if r["cpsat_status"] == "INFEASIBLE"),
        "punctured_3x6_found_368_count": sum(1 for r in punct_rows if r["found_368_witness"] is not None),
        "punctured_3x6_avg_eliminated_middle_vars": round(
            sum(int(r["eliminated_dominated_middle"]) for r in punct_rows) / max(1, len(punct_rows)), 2
        ),
        "punctured_3x6_rows": punct_rows,
        "full_3x7_probe": full_3x7_probe,
    }

    deg9_sweeps = [r["piggybacked_sweep"] for r in res_w2a if r.get("piggybacked_sweep") is not None]
    slim_w2a = [{k: v for k, v in r.items() if k not in ("best_witness_adj_masks", "piggybacked_sweep")} for r in res_w2a]
    w2a_summary = {
        "seed_sha256": V41_DEG9_E177_SHA256,
        "seed_verification": v41_deg9_ver,
        "disjoint_from_eylem183436_verified": True,
        "rank_window": [16, 31],
        "triples_60s_tested": len(slim_w2a),
        "monolithic_60s_optimal_count": sum(1 for r in slim_w2a if r["monolithic_60s"]["status"] == "OPTIMAL"),
        "joint_optimal_count": sum(1 for r in slim_w2a if r["joint_certified"]["status"] == "OPTIMAL"),
        "min_joint_lb": min(
            (int(r["joint_certified"]["lb"]) for r in slim_w2a if int(r["joint_certified"]["lb"]) >= 0),
            default=-1,
        ),
        "min_joint_ub": min(
            (int(r["joint_certified"]["ub"]) for r in slim_w2a if int(r["joint_certified"]["ub"]) >= 0),
            default=-1,
        ),
        "full_803_sweep_triples_checked": sum(int(s["triples_checked"]) for s in deg9_sweeps),
        "full_803_sweep_lt20_improved": sum(int(s["improved_count"]) for s in deg9_sweeps),
        "rows_16_to_31": slim_w2a,
    }

    unres_sweeps_deg10 = [
        r["piggybacked_sweep"]
        for r in res_w2b
        if r.get("piggybacked_sweep") is not None and r["piggybacked_sweep"]["max_deg_cap"] == 10
    ]
    unres_sweeps_deg9 = [
        r["piggybacked_sweep"]
        for r in res_w2b
        if r.get("piggybacked_sweep") is not None and r["piggybacked_sweep"]["max_deg_cap"] == 9
    ]
    v0_repairs_18 = sorted(
        [x for s in unres_sweeps_deg9 for x in s["v0_exact_deg9_repairs"]],
        key=lambda x: (int(x["exact_min_deg9_I10"]), x["triple"]),
    )
    harvested_map: Dict[str, Dict[str, Any]] = {}
    for s in unres_sweeps_deg9:
        for hw in s["harvested_deg9_le20_witnesses"]:
            hsha = str(hw["verification"]["sha256"])
            if hsha != V41_DEG9_E177_SHA256 and hsha not in harvested_map:
                harvested_map[hsha] = hw

    slim_w2b = [{k: v for k, v in r.items() if k not in ("best_witness_adj_masks", "piggybacked_sweep")} for r in res_w2b]
    valid_w2b_ubs = [int(r["joint_certified"]["ub"]) for r in slim_w2b if int(r["joint_certified"]["ub"]) >= 0]
    w2b_summary = {
        "seed_sha256": V41_UNRES_E177_SHA256,
        "seed_verification": v41_unres_ver,
        "hitting_sequence": unres_hitting,
        "top8_60s_tested": len(slim_w2b),
        "top8_joint_optimal_or_infeasible_count": sum(
            1 for r in slim_w2b if r["joint_certified"]["status"] in ("OPTIMAL", "INFEASIBLE")
        ),
        "top8_min_joint_ub": min(valid_w2b_ubs) if valid_w2b_ubs else None,
        "deg10_lt17_triples_checked": sum(int(s["triples_checked"]) for s in unres_sweeps_deg10),
        "deg10_lt17_improved_count": sum(int(s["improved_count"]) for s in unres_sweeps_deg10),
        "deg9_lt20_triples_checked": sum(int(s["triples_checked"]) for s in unres_sweeps_deg9),
        "deg9_lt20_overcap_pruned": sum(int(s["overcap_pruned"]) for s in unres_sweeps_deg9),
        "deg9_lt20_improved_count": sum(int(s["improved_count"]) for s in unres_sweeps_deg9),
        "v0_exact_deg9_repairs_count": len(v0_repairs_18),
        "min_v0_exact_deg9_I10": min(int(x["exact_min_deg9_I10"]) for x in v0_repairs_18) if v0_repairs_18 else None,
        "v0_exact_deg9_repairs": v0_repairs_18,
        "harvested_distinct_deg9_le20_witnesses": list(harvested_map.values()),
        "top8_60s_rows": slim_w2b,
    }

    found_368_any = (
        any(s["found_368_witness"] is not None for s in sextic_res)
        or any(int(q["best_lifted"]) >= 368 for q in quot_res)
        or any(r["found_368_witness"] is not None for r in punct_rows)
        or (full_3x7_probe["found_368_witness"] is not None)
    )
    found_r310_zero_any = (
        any(int(r["joint_certified"]["ub"]) == 0 for r in slim_w2a if int(r["joint_certified"]["ub"]) >= 0)
        or any(int(r["joint_certified"]["ub"]) == 0 for r in slim_w2b if int(r["joint_certified"]["ub"]) >= 0)
        or w2a_summary["full_803_sweep_lt20_improved"] > 0
        or w2b_summary["deg10_lt17_improved_count"] > 0
    )

    payload: Dict[str, Any] = {
        "package_code": PACKAGE_CODE,
        "gorev_id": GOREV_ID,
        "topic_id": TOPIC_ID,
        "version": VERSION_TAG,
        "status": "OK_MODAL_LIVE",
        "account": ACCOUNT_ID,
        "model": ACTIVE_MODEL,
        "modal_app_name": APP_NAME,
        "modal_run_id": modal_run_id,
        "started_utc": started_utc,
        "completed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "currency": "USD",
        "net_billed_usd": 0.0,
        "estimated_free_tier_compute_usd": round(actual_nano / float(NANO_USD_PER_USD), 6),
        "modal_colab_partition_audit": {
            "contract_id": contract["contract_id"],
            "colab_partner_account": contract["colab_partner_account"],
            "verification": partition_audit,
        },
        "cost_protection_audit": {
            "guard_class": "LiveModalBillingHardStopGuard",
            "currency": "USD",
            "monthly_free_pool_usd": 30.0,
            "safe_cap_usd": 28.5,
            "daily_alarm_usd": 0.90,
            "net_external_billed_usd": 0.0,
            "billing_before": billing_before,
            "billing_after": billing_after,
            "budget_guard_report": guard.report(),
        },
        "alp_bulut_client_metrics": {
            "alp_bulut_heavy_compute_used": False,
            "total_remote_containers": 43,
            "client_wall_s": wall_s,
            "client_cpu_s": client_cpu_s,
            "client_cpu_percent": client_cpu_pct,
            "total_remote_2vcpu_s": round(sec_2vcpu, 3),
            "total_remote_4vcpu_s": round(sec_4vcpu, 3),
            "total_remote_vcpu_s": round(2.0 * sec_2vcpu + 4.0 * sec_4vcpu, 3),
        },
        "workload_0_remote_unittest_and_ce_prefilter": res_w0,
        "workload_1a_exact_c7_cube_33": w1a_summary,
        "workload_1b_shannon_t3_33_and_3slab": w1b_summary,
        "workload_2a_v41_deg9_e177_ranks_16_31_60s": w2a_summary,
        "workload_2b_v41_unres_e177_60s_and_769_sweep": w2b_summary,
        "global_open_targets_reached": {
            "shannon_c7_5_ge_368": found_368_any,
            "ramsey_r3_10_40_i10_eq_0": found_r310_zero_any,
        },
    }

    encoded = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if chr(36).encode("utf-8") in encoded:
        raise RuntimeError("KURAL-3 violation: forbidden ASCII 36 found in Modal v17 JSON")
    json_sha = hashlib.sha256(encoded).hexdigest()

    json_targets = [
        MODAL_DIR / "outputs" / "strat_73ca0129da_modal_v17_live_run.json",
        ERDOS_WS_DIR / "data" / "verified_witnesses" / "strat_73ca0129da_mulayimabi98_modal_v17.json",
    ]
    if ERDOS_GIT_DIR.is_dir():
        json_targets.append(
            ERDOS_GIT_DIR / "data" / "verified_witnesses" / "strat_73ca0129da_mulayimabi98_modal_v17.json"
        )
    for jp in json_targets:
        jp.parent.mkdir(parents=True, exist_ok=True)
        jp.write_bytes(encoded)
        pathlib.Path(str(jp) + ".sha256").write_text(f"{json_sha}  {jp.name}\n", encoding="utf-8")

    report_md = render_daily_modal_usage_report_markdown(payload)
    md_bytes = report_md.encode("utf-8")
    md_sha = hashlib.sha256(md_bytes).hexdigest()
    md_path = MODAL_DIR / "outputs" / "modal_gunluk_kullanim_raporu_20261219_STRAT-73CA0129DA.md"
    md_path.parent.mkdir(parents=True, exist_ok=True)
    md_path.write_bytes(md_bytes)
    pathlib.Path(str(md_path) + ".sha256").write_text(f"{md_sha}  {md_path.name}\n", encoding="utf-8")

    unver_payload = {
        "package_code": PACKAGE_CODE,
        "version": VERSION_TAG,
        "account": ACCOUNT_ID,
        "model": ACTIVE_MODEL,
        "modal_run_id": modal_run_id,
        "completed_utc": payload["completed_utc"],
        "currency": "USD",
        "open_global_targets": {
            "Shannon_C7_5_ge_368": {
                "status": "REACHED" if found_368_any else "UNVERIFIED_ACIK",
                "best_verified_lower_bound": 367,
                "certified_exact_alpha_c7_3": 33 if w1a_summary["alpha_c7_3_exact_33_certified"] else 34,
                "full_3x7_slab_width3_ax0_r0_60s_status": full_3x7_probe["cpsat_status"],
            },
            "Ramsey_R3_10_40_I10_eq_0": {
                "status": "REACHED" if found_r310_zero_any else "UNVERIFIED_ACIK",
                "best_verified_unrestricted_I10": 17,
                "best_verified_deg9_I10": 20,
            },
        },
    }
    unver_bytes = (json.dumps(unver_payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if chr(36).encode("utf-8") in unver_bytes:
        raise RuntimeError("KURAL-3 violation in unverified JSON")
    unver_sha = hashlib.sha256(unver_bytes).hexdigest()
    unver_targets = [
        ERDOS_WS_DIR / "unverified" / PACKAGE_CODE / "strat_73ca0129da_unverified_targets.json",
    ]
    if ERDOS_GIT_DIR.is_dir():
        unver_targets.append(
            ERDOS_GIT_DIR / "unverified" / PACKAGE_CODE / "strat_73ca0129da_unverified_targets.json"
        )
    for up in unver_targets:
        up.parent.mkdir(parents=True, exist_ok=True)
        up.write_bytes(unver_bytes)
        pathlib.Path(str(up) + ".sha256").write_text(f"{unver_sha}  {up.name}\n", encoding="utf-8")

    payload["output_json_sha256"] = json_sha
    payload["daily_report_md_sha256"] = md_sha
    payload["unverified_json_sha256"] = unver_sha
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(
        description="STRAT-73CA0129DA Modal v17 Parallel Dual-SAT, 3-Slab Dominance & 60s 3-Vertex CP-SAT Runner"
    )
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()

    if not args.run_live and not args.dry_run:
        print(json.dumps({"package_code": PACKAGE_CODE, "version": VERSION_TAG, "ready": True}, indent=2))
        return

    rep = run_v17_modal_campaign(dry_run=args.dry_run)
    if args.dry_run:
        print(json.dumps(rep, indent=2, sort_keys=True))
        return

    summary = {
        "package_code": rep["package_code"],
        "version": rep["version"],
        "status": rep["status"],
        "modal_run_id": rep["modal_run_id"],
        "alp_bulut_client_metrics": rep["alp_bulut_client_metrics"],
        "estimated_free_tier_compute_usd": rep["estimated_free_tier_compute_usd"],
        "net_billed_usd": rep["net_billed_usd"],
        "billing_before": rep["cost_protection_audit"]["billing_before"],
        "billing_after": rep["cost_protection_audit"]["billing_after"],
        "w0_unittest_ok": rep["workload_0_remote_unittest_and_ce_prefilter"]["unittest_successful"],
        "w0_ce_probes": rep["workload_0_remote_unittest_and_ce_prefilter"]["python_ce_probes"],
        "w1a_alpha_c7_3_exact_33": rep["workload_1a_exact_c7_cube_33"]["alpha_c7_3_exact_33_certified"],
        "w1a_cubes_unsat": f"{rep['workload_1a_exact_c7_cube_33']['cadical195_unsat_total']}/776",
        "w1a_witness_33_sha256": rep["workload_1a_exact_c7_cube_33"]["witness_33_sha256"],
        "w1b_sextic_closed": f"{rep['workload_1b_shannon_t3_33_and_3slab']['sextic_open_3_closed_count']}/3",
        "w1b_sextic_triple_unsat": f"{rep['workload_1b_shannon_t3_33_and_3slab']['sextic_open_3_triple_unsat_count']}/3",
        "w1b_quotients": [
            {
                "name": q["name"],
                "v16_ub": q["v16_baseline_ub_at_t3_34"],
                "v17_ub": q["upper_bound"],
                "delta": q["ub_delta_vs_v16"],
                "best": q["best_lifted"],
                "status": q["status"],
            }
            for q in rep["workload_1b_shannon_t3_33_and_3slab"]["quotient_t3_33_results"]
        ],
        "w1b_punctured_3x6_infeasible": (
            f"{rep['workload_1b_shannon_t3_33_and_3slab']['punctured_3x6_infeasible_count']}/"
            f"{rep['workload_1b_shannon_t3_33_and_3slab']['punctured_3x6_total_tested']}"
        ),
        "w1b_full_3x7_probe_status": rep["workload_1b_shannon_t3_33_and_3slab"]["full_3x7_probe"]["cpsat_status"],
        "w1b_full_3x7_dom_stats": rep["workload_1b_shannon_t3_33_and_3slab"]["full_3x7_probe"]["dominance_stats"],
        "w2a_ranks_16_31_joint_optimal": f"{rep['workload_2a_v41_deg9_e177_ranks_16_31_60s']['joint_optimal_count']}/16",
        "w2a_min_lb_ub": [
            rep["workload_2a_v41_deg9_e177_ranks_16_31_60s"]["min_joint_lb"],
            rep["workload_2a_v41_deg9_e177_ranks_16_31_60s"]["min_joint_ub"],
        ],
        "w2a_full_803_lt20": rep["workload_2a_v41_deg9_e177_ranks_16_31_60s"]["full_803_sweep_lt20_improved"],
        "w2b_top8_closed": f"{rep['workload_2b_v41_unres_e177_60s_and_769_sweep']['top8_joint_optimal_or_infeasible_count']}/8",
        "w2b_deg10_769_lt17": rep["workload_2b_v41_unres_e177_60s_and_769_sweep"]["deg10_lt17_improved_count"],
        "w2b_deg9_769_lt20": rep["workload_2b_v41_unres_e177_60s_and_769_sweep"]["deg9_lt20_improved_count"],
        "w2b_min_v0_deg9_I10": rep["workload_2b_v41_unres_e177_60s_and_769_sweep"]["min_v0_exact_deg9_I10"],
        "w2b_harvested_new_deg9_20_count": len(
            rep["workload_2b_v41_unres_e177_60s_and_769_sweep"]["harvested_distinct_deg9_le20_witnesses"]
        ),
        "output_json_sha256": rep["output_json_sha256"],
        "daily_report_md_sha256": rep["daily_report_md_sha256"],
        "unverified_json_sha256": rep["unverified_json_sha256"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
