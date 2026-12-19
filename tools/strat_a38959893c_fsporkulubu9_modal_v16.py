#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""STRAT-A38959893C (v16_fsporkulubu9, fsporkulubu9@gmail.com / Gemini 4 Carbon):
Modal 30.00 USD/month Free-Tier Parallel SAT, CP-SAT, Bitset-BnB & Guided Tabu Runner
for Shannon Capacity of C_7^5 (>=368 target) and Ramsey R(3,10; 40) (I_10 = 0 target).

100 percent of combinatorial enumeration, Lee-spectrum hashing, inclusion-exclusion,
4-tuple ranking, SAT, CP-SAT, Bitset-BnB, and Guided Tabu runs inside Modal serverless
4-vCPU containers (< 1 percent alp-bulut orchestrator CPU, 0.00 USD net external spend).

Strict compliance: zero ASCII 36 (KURAL-3), zero ast.Assert.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
from itertools import combinations
import json
import math
import os
import pathlib
import random
import resource
import socket
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

THIS_DIR = pathlib.Path(__file__).resolve().parent
PROJECTS_DIR = THIS_DIR.parent if THIS_DIR.name == "modal-paralel-dogrulayici" else THIS_DIR.parent.parent
MODAL_DIR = PROJECTS_DIR / "modal-paralel-dogrulayici"
ERDOS_WS_DIR = PROJECTS_DIR / "erdos-kucuk-degerler"
ERDOS_GIT_DIR = PROJECTS_DIR / "github" / "erdos-kucuk-degerler"
for _p in (str(THIS_DIR), str(MODAL_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import importlib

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

PACKAGE_CODE: str = "STRAT-A38959893C"
TOPIC_ID: str = "KONU-4-ONCU-ARGE-VITRIN"
ACCOUNT_ID: str = "fsporkulubu9@gmail.com"
ACTIVE_MODEL: str = "Gemini 4 Carbon (Karbon)"
VERSION_TAG: str = "v16_fsporkulubu9"
APP_NAME: str = "strat-a38959893c-fsporkulubu9-modal-v16"

N_C7_5: int = 7 ** 5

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

DEG9_SEED: Tuple[int, ...] = (
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4381483524, 52083820800, 44095799330,
)

UNRES_SEED: Tuple[int, ...] = (
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330,
)

SEED_367_CANONICAL_SHA256: str = "eaf379f4e4eb9b7fb98f1cf2c656d156d10b6e75ca41e4a59e22f6097650c00f"
DEG9_SEED_CANONICAL_SHA256: str = "64907c7ec99068c34a34b20869202e40a47f961c28e43be0807da6b061c9483c"
UNRES_SEED_CANONICAL_SHA256: str = "85b3a983685bdff8e9b6f08d032168a09feacda834ce7c073e6a940559038a21"

TOPOLOGIES_3V_7: Tuple[Tuple[str, Tuple[int, int, int]], ...] = (
    ("k2_uv", (1, 0, 0)),
    ("k2_uw", (0, 1, 0)),
    ("k2_vw", (0, 0, 1)),
    ("p3_u", (1, 1, 0)),
    ("p3_v", (1, 0, 1)),
    ("p3_w", (0, 1, 1)),
    ("e0_empty", (0, 0, 0)),
)

S4_ORBITS_4V: Tuple[Tuple[str, Tuple[Tuple[int, int], ...], int], ...] = (
    ("4K1", (), 1),
    ("K2_plus_2K1", ((0, 1),), 6),
    ("2K2", ((0, 1), (2, 3)), 3),
    ("P3_plus_K1", ((0, 1), (0, 2)), 12),
    ("K1_3_claw", ((0, 1), (0, 2), (0, 3)), 4),
    ("P4_path", ((0, 1), (1, 2), (2, 3)), 12),
    ("C4_cycle", ((0, 1), (1, 2), (2, 3), (0, 3)), 3),
)


def encode_c7_5(t: Sequence[int]) -> int:
    return (((t[0] * 7 + t[1]) * 7 + t[2]) * 7 + t[3]) * 7 + t[4]


def decode_c7_5(idx: int) -> Tuple[int, int, int, int, int]:
    a = idx
    e = a % 7
    a //= 7
    d = a % 7
    a //= 7
    c = a % 7
    a //= 7
    b = a % 7
    a //= 7
    return (a, b, c, d, e)


def c7_conflict(u: Sequence[int], v: Sequence[int]) -> bool:
    for a, b in zip(u, v):
        d = (a - b) % 7
        if d not in (0, 1, 6):
            return False
    return True


def lee_linf_dist(u: Sequence[int], v: Sequence[int]) -> int:
    m = 0
    for a, b in zip(u, v):
        d = (a - b) % 7
        if d > 3:
            d = 7 - d
        if d > m:
            m = d
    return m


def lee_l1_dist(u: Sequence[int], v: Sequence[int]) -> int:
    tot = 0
    for a, b in zip(u, v):
        d = (a - b) % 7
        if d > 3:
            d = 7 - d
        tot += d
    return tot


def verify_c7_5_code(codewords: Sequence[Sequence[int]], with_spectrum: bool = False) -> Dict[str, Any]:
    tuples = sorted(set(tuple(int(x) % 7 for x in cw) for cw in codewords))
    conflicts = 0
    for i in range(len(tuples)):
        ui = tuples[i]
        for j in range(i + 1, len(tuples)):
            if c7_conflict(ui, tuples[j]):
                conflicts += 1
    canonical = json.dumps([list(t) for t in tuples], separators=(",", ":"))
    sha = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out: Dict[str, Any] = {
        "count": len(tuples),
        "conflicts": conflicts,
        "valid": (conflicts == 0 and len(tuples) == len(codewords)),
        "codewords_sha256": sha,
    }
    if with_spectrum and conflicts == 0:
        l1_hist = Counter(lee_l1_dist(tuples[i], tuples[j]) for i in range(len(tuples)) for j in range(i + 1, len(tuples)))
        out["lee_l1_hist_sha16"] = hashlib.sha256(
            json.dumps(sorted(l1_hist.items()), separators=(",", ":")).encode("utf-8")
        ).hexdigest()[:16]
    return out


def apply_c7_5_gen(v: Tuple[int, int, int, int, int], gen: Dict[str, Any]) -> Tuple[int, int, int, int, int]:
    kind = str(gen["kind"])
    if kind == "shift":
        s = gen["vec"]
        return tuple((v[i] + int(s[i])) % 7 for i in range(5))
    if kind == "neg":
        return tuple((-v[i]) % 7 for i in range(5))
    if kind == "neg_axes":
        axes = set(int(x) for x in gen["axes"])
        return tuple((-v[i]) % 7 if i in axes else v[i] for i in range(5))
    if kind == "perm":
        p = gen["perm"]
        return tuple(v[int(p[i])] for i in range(5))
    if kind == "signed_perm":
        p = gen["perm"]
        axes = set(int(x) for x in gen["axes"])
        return tuple((-v[int(p[i])]) % 7 if i in axes else v[int(p[i])] for i in range(5))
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


def eval_sextic_or_quintic_form(form_name: str, p: Tuple[int, int, int, int, int]) -> int:
    x0, x1, x2, x3, x4 = p
    if form_name == "quintic_diff_5th":
        return (
            (x0 - x1) ** 5 + (x1 - x2) ** 5 + (x2 - x3) ** 5 + (x3 - x4) ** 5 + (x4 - x0) ** 5
        ) % 7
    if form_name == "sextic_fermat_hamming_weight":
        return (x0**6 + x1**6 + x2**6 + x3**6 + x4**6) % 7
    if form_name == "sextic_weighted_fermat_12345":
        return (x0**6 + 2 * (x1**6) + 3 * (x2**6) + 4 * (x3**6) + 5 * (x4**6)) % 7
    if form_name == "sextic_diff_6th":
        return (
            (x0 - x1) ** 6 + (x1 - x2) ** 6 + (x2 - x3) ** 6 + (x3 - x4) ** 6 + (x4 - x0) ** 6
        ) % 7
    if form_name == "sextic_cyc_4_2":
        return (
            (x0**4) * (x1**2)
            + (x1**4) * (x2**2)
            + (x2**4) * (x3**2)
            + (x3**4) * (x4**2)
            + (x4**4) * (x0**2)
        ) % 7
    if form_name == "sextic_cyc_2_2_2":
        return (
            (x0**2) * (x1**2) * (x2**2)
            + (x1**2) * (x2**2) * (x3**2)
            + (x2**2) * (x3**2) * (x4**2)
            + (x3**2) * (x4**2) * (x0**2)
            + (x4**2) * (x0**2) * (x1**2)
        ) % 7
    if form_name == "sextic_trace_cube_pair":
        return (
            (x0 + x1 + x2) ** 6
            + (x2 + x3 + x4) ** 6
            + (x4 + x0 + x1) ** 6
            + (x0 * x1 * x2 * x3 * x4 * x0)
        ) % 7
    raise ValueError(f"Unknown polynomial form: {form_name}")


def audit_all_8171255_triples_3to4_local_opt(codewords: Sequence[Sequence[int]]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    seed_tuples = [tuple(int(x) % 7 for x in cw) for cw in codewords]
    n_seed = len(seed_tuples)
    ver = verify_c7_5_code(seed_tuples, with_spectrum=True)

    owners: List[List[int]] = [[] for _ in range(N_C7_5)]
    for idx_c, fp in enumerate(seed_tuples):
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
                            owners[encode_c7_5((a0, a1, a2, a3, a4))].append(idx_c)

    unblocked_count = sum(1 for ow in owners if len(ow) == 0)
    u1: List[List[Tuple[int, int, int, int, int]]] = [[] for _ in range(n_seed)]
    p2: Dict[Tuple[int, int], List[Tuple[int, int, int, int, int]]] = {}
    t3: Dict[Tuple[int, int, int], List[Tuple[int, int, int, int, int]]] = {}
    for v_id, ow in enumerate(owners):
        deg_ow = len(ow)
        if deg_ow == 1:
            u1[ow[0]].append(decode_c7_5(v_id))
        elif deg_ow == 2:
            p2.setdefault((ow[0], ow[1]), []).append(decode_c7_5(v_id))
        elif deg_ow == 3:
            t3.setdefault((ow[0], ow[1], ow[2]), []).append(decode_c7_5(v_id))

    imp_1to2 = 0
    for ulist in u1:
        k_len = len(ulist)
        for a in range(k_len):
            for b in range(a + 1, k_len):
                if not c7_conflict(ulist[a], ulist[b]):
                    imp_1to2 += 1

    ball_adj: List[Set[int]] = [set() for _ in range(n_seed)]
    overlapping_pairs: List[Tuple[int, int]] = []
    for i in range(n_seed):
        ci = seed_tuples[i]
        for j in range(i + 1, n_seed):
            if lee_linf_dist(ci, seed_tuples[j]) <= 2:
                ball_adj[i].add(j)
                ball_adj[j].add(i)
                overlapping_pairs.append((i, j))

    imp_2to3 = 0
    for (i, j) in overlapping_pairs:
        pool2 = u1[i] + u1[j] + p2.get((i, j), [])
        m2 = len(pool2)
        nadj2 = [0] * m2
        for a in range(m2):
            pa = pool2[a]
            for b in range(a + 1, m2):
                if not c7_conflict(pa, pool2[b]):
                    nadj2[a] |= 1 << b
                    nadj2[b] |= 1 << a
        found3 = False
        for a in range(m2):
            ma = nadj2[a]
            for b in range(a + 1, m2):
                if (ma >> b) & 1:
                    if (ma & nadj2[b]) >> (b + 1):
                        found3 = True
                        break
            if found3:
                break
        if found3:
            imp_2to3 += 1

    conn_triples: Set[Tuple[int, int, int]] = set(t3.keys())
    for center in range(n_seed):
        nbrs = sorted(ball_adj[center])
        for idx1 in range(len(nbrs)):
            u = nbrs[idx1]
            for idx2 in range(idx1 + 1, len(nbrs)):
                w = nbrs[idx2]
                a, b, c = sorted((center, u, w))
                conn_triples.add((a, b, c))

    imp_3to4 = 0
    max_pool3 = 0
    for (i, j, k) in conn_triples:
        pool3 = (
            u1[i] + u1[j] + u1[k]
            + p2.get((i, j), []) + p2.get((i, k), []) + p2.get((j, k), [])
            + t3.get((i, j, k), [])
        )
        m3 = len(pool3)
        if m3 > max_pool3:
            max_pool3 = m3
        if m3 < 4:
            continue
        nadj3 = [0] * m3
        for a in range(m3):
            pa = pool3[a]
            for b in range(a + 1, m3):
                if not c7_conflict(pa, pool3[b]):
                    nadj3[a] |= 1 << b
                    nadj3[b] |= 1 << a
        found4 = False
        for a in range(m3):
            ma = nadj3[a]
            for b in range(a + 1, m3):
                if not ((ma >> b) & 1):
                    continue
                mab = ma & nadj3[b]
                for c in range(b + 1, m3):
                    if not ((mab >> c) & 1):
                        continue
                    if (mab & nadj3[c]) >> (c + 1):
                        found4 = True
                        break
                if found4:
                    break
            if found4:
                break
        if found4:
            imp_3to4 += 1

    return {
        "verified": ver,
        "unblocked_vertices": unblocked_count,
        "overlapping_pairs_checked": len(overlapping_pairs),
        "connected_triples_checked": len(conn_triples),
        "total_triples_c367_3": n_seed * (n_seed - 1) * (n_seed - 2) // 6,
        "max_freed_pool_size_3": max_pool3,
        "improvements_1to2": imp_1to2,
        "improvements_2to3": imp_2to3,
        "improvements_3to4": imp_3to4,
        "all_8171255_triples_3to4_local_optimum_certified": (
            ver["valid"] and unblocked_count == 0 and imp_1to2 == 0 and imp_2to3 == 0 and imp_3to4 == 0
        ),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def enumerate_indep_sets_bitmask(adj_masks: Sequence[int], k: int, cutoff: int = 250000) -> List[int]:
    n = len(adj_masks)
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


def verify_ramsey_graph_exact(adj_masks: Sequence[int], cutoff: int = 100000) -> Dict[str, Any]:
    n = len(adj_masks)
    adj = [int(x) for x in adj_masks]
    sym_ok = True
    for u in range(n):
        if (adj[u] >> u) & 1:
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
    i10_list = enumerate_indep_sets_bitmask(adj, 10, cutoff=cutoff)
    degs = [x.bit_count() for x in adj]
    deg_hist = {str(d): degs.count(d) for d in sorted(set(degs))}
    sha = hashlib.sha256(json.dumps(adj, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "ok": sym_ok,
        "n": n,
        "edges": sum(degs) // 2,
        "triangles": triangles,
        "exact_I10": len(i10_list),
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "deg_hist": deg_hist,
        "deg_valid_4_9": (min(degs) >= 4 and max(degs) <= 9) if degs else False,
        "is_ramsey_r3_10_witness": (sym_ok and triangles == 0 and len(i10_list) == 0),
        "sha256": sha,
    }


def compute_exact_hitting_sequence_40(adj_masks: Sequence[int]) -> Dict[str, Any]:
    n = len(adj_masks)
    i10 = enumerate_indep_sets_bitmask(adj_masks, 10, cutoff=5000)
    m_sets = len(i10)
    if m_sets > 24:
        raise ValueError(f"Inclusion-exclusion expects <= 24 sets, got {m_sets}")

    total_sub = 1 << m_sets
    union_masks = [0] * total_sub
    signed_by_avoided_size = [0] * (n + 1)
    signed_by_avoided_size[0] = 1
    for sub in range(1, total_sub):
        lsb = sub & -sub
        idx = lsb.bit_length() - 1
        prev = sub ^ lsb
        um = union_masks[prev] | i10[idx]
        union_masks[sub] = um
        sz = um.bit_count()
        if sub.bit_count() & 1:
            signed_by_avoided_size[sz] -= 1
        else:
            signed_by_avoided_size[sz] += 1

    tau: List[int] = []
    for k in range(n + 1):
        tot = 0
        for u_sz in range(n - k + 1):
            coeff = signed_by_avoided_size[u_sz]
            if coeff != 0:
                tot += coeff * math.comb(n - u_sz, k)
        tau.append(tot)

    bf_0 = 1 if m_sets == 0 else 0
    bf_1 = sum(1 for u in range(n) if all((s >> u) & 1 for s in i10))
    bf_2 = sum(1 for u, v in combinations(range(n), 2) if all((s & ((1 << u) | (1 << v))) != 0 for s in i10))
    bf_3 = sum(
        1
        for u, v, w in combinations(range(n), 3)
        if all((s & ((1 << u) | (1 << v) | (1 << w))) != 0 for s in i10)
    )
    if (tau[0], tau[1], tau[2], tau[3]) != (bf_0, bf_1, bf_2, bf_3):
        raise RuntimeError("Inclusion-exclusion mismatch against brute force k=0..3")
    return {
        "n": n,
        "i10_count": m_sets,
        "v0_participation": sum(1 for s in i10 if s & 1),
        "tau_0_to_10": tau[:11],
        "tau_full_0_to_40": tau,
        "min_hitting_size": next((k for k, val in enumerate(tau) if val > 0), -1),
        "brute_force_k0_to_k3_verified": True,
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


def rank_zero_remainder_4tuples(
    adj_masks: Sequence[int],
    require_vertex: Optional[int] = None,
) -> List[Tuple[int, int, Tuple[int, int, int, int]]]:
    i10 = enumerate_indep_sets_bitmask(adj_masks, 10, cutoff=5000)
    n = len(adj_masks)
    v_freq = [sum(1 for s in i10 if (s >> v) & 1) for v in range(n)]
    out: List[Tuple[int, int, Tuple[int, int, int, int]]] = []
    for u in range(n):
        mu = 1 << u
        fu = v_freq[u]
        for v in range(u + 1, n):
            muv = mu | (1 << v)
            fuv = fu + v_freq[v]
            for w in range(v + 1, n):
                muvw = muv | (1 << w)
                fuvw = fuv + v_freq[w]
                for z in range(w + 1, n):
                    q = (u, v, w, z)
                    if require_vertex is not None and require_vertex not in q:
                        continue
                    m4 = muvw | (1 << z)
                    if all((s & m4) != 0 for s in i10):
                        e_in = (
                            ((adj_masks[u] >> v) & 1)
                            + ((adj_masks[u] >> w) & 1)
                            + ((adj_masks[u] >> z) & 1)
                            + ((adj_masks[v] >> w) & 1)
                            + ((adj_masks[v] >> z) & 1)
                            + ((adj_masks[w] >> z) & 1)
                        )
                        out.append((fuvw + v_freq[z], e_in, q))
    out.sort(key=lambda item: (-item[0], item[1], item[2]))
    return out


def _count_induced_ik_excluding(
    m_base: Sequence[int], act: Sequence[int], union_act_mask: int, k_need: int
) -> int:
    forb = 0
    cm = union_act_mask
    while cm:
        lsb = cm & -cm
        ai = lsb.bit_length() - 1
        cm ^= lsb
        forb |= 1 << act[ai]
    sub_vs = [i for i in range(len(m_base)) if not ((forb >> i) & 1)]
    ks = len(sub_vs)
    if ks < k_need:
        return 0
    sm = [0] * ks
    for ii, vis in enumerate(sub_vs):
        row = m_base[vis]
        acc = 0
        for jj, vjs in enumerate(sub_vs):
            if (row >> vjs) & 1:
                acc |= 1 << jj
        sm[ii] = acc
    return len(enumerate_indep_sets_bitmask(sm, k_need, cutoff=200000))


def reconstruct_3v_graph(
    base_masks: Sequence[int],
    triple: Tuple[int, int, int],
    verts_37: Sequence[int],
    act_indices_37: Sequence[int],
    edges_T: Tuple[int, int, int],
    act_mask_u: int,
    act_mask_v: int,
    act_mask_w: int,
) -> List[int]:
    u_del, v_del, w_del = triple
    e_uv, e_uw, e_vw = edges_T
    n = len(base_masks)
    new_masks = [int(x) for x in base_masks]
    clear_bits = ~((1 << u_del) | (1 << v_del) | (1 << w_del))
    for x in range(n):
        new_masks[x] &= clear_bits
    new_masks[u_del] = new_masks[v_del] = new_masks[w_del] = 0
    if e_uv:
        new_masks[u_del] |= 1 << v_del
        new_masks[v_del] |= 1 << u_del
    if e_uw:
        new_masks[u_del] |= 1 << w_del
        new_masks[w_del] |= 1 << u_del
    if e_vw:
        new_masks[v_del] |= 1 << w_del
        new_masks[w_del] |= 1 << v_del
    for a_i, idx37 in enumerate(act_indices_37):
        vi = verts_37[idx37]
        if (act_mask_u >> a_i) & 1:
            new_masks[u_del] |= 1 << vi
            new_masks[vi] |= 1 << u_del
        if (act_mask_v >> a_i) & 1:
            new_masks[v_del] |= 1 << vi
            new_masks[vi] |= 1 << v_del
        if (act_mask_w >> a_i) & 1:
            new_masks[w_del] |= 1 << vi
            new_masks[vi] |= 1 << w_del
    return new_masks


def reconstruct_4v_graph(
    base_masks: Sequence[int],
    quad: Tuple[int, int, int, int],
    verts_36: Sequence[int],
    act_indices_36: Sequence[int],
    edges_Q: Sequence[Tuple[int, int]],
    act_masks_4: Tuple[int, int, int, int],
) -> List[int]:
    n = len(base_masks)
    new_masks = [int(x) for x in base_masks]
    clear_bits = ~(sum(1 << qv for qv in quad))
    for x in range(n):
        new_masks[x] &= clear_bits
    for qv in quad:
        new_masks[qv] = 0
    for a_idx, b_idx in edges_Q:
        ua, ub = quad[a_idx], quad[b_idx]
        new_masks[ua] |= 1 << ub
        new_masks[ub] |= 1 << ua
    for a_i, idx36 in enumerate(act_indices_36):
        vi = verts_36[idx36]
        for pos in range(4):
            if (act_masks_4[pos] >> a_i) & 1:
                qp = quad[pos]
                new_masks[qp] |= 1 << vi
                new_masks[vi] |= 1 << qp
    return new_masks


# ---------------------------------------------------------------------------
# Remote Modal Worker Core Functions (Executed 100% Inside Modal Cloud)
# ---------------------------------------------------------------------------

def run_worker_0_base_capacities_and_frontier_prep_core() -> Dict[str, Any]:
    """Inside Modal 4-vCPU container (zero alp-bulut CPU!):
    1. Prove alpha(C_7^1) = 3, alpha(C_7^2) = 10, AND exact alpha(C_7^3) = 33;
    2. Verify DEG9_SEED and UNRES_SEED, compute exact 41-term hitting sequence tau_0..40(unres_17),
       and rank all 769 unres_17 3-tuples, 751 unres_17 v0-quads, and 256 disjoint v25 quads [128..383].
    """
    from ortools.sat.python import cp_model
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType
    Solver = importlib.import_module("pysat.solvers").Solver

    t0 = time.perf_counter()

    # 1. C_7^1 = 3
    pts1 = [(a,) for a in range(7)]
    edges1 = [(i, j) for i in range(7) for j in range(i + 1, 7) if (pts1[i][0] - pts1[j][0]) % 7 in (0, 1, 6)]
    cnf1 = [[-(i + 1), -(j + 1)] for (i, j) in edges1]
    cnf1_ge4 = cnf1 + CardEnc.atleast(lits=list(range(1, 8)), bound=4, top_id=7, encoding=EncType.totalizer).clauses
    with Solver(name="cadical195", bootstrap_with=cnf1_ge4) as s:
        sat1_cad = bool(s.solve())
    with Solver(name="glucose42", bootstrap_with=cnf1_ge4) as s:
        sat1_glu = bool(s.solve())
    wit1 = [(0,), (2,), (4,)]
    wit1_ok = len(wit1) == 3 and all((wit1[i][0] - wit1[j][0]) % 7 not in (0, 1, 6) for i in range(3) for j in range(i + 1, 3))
    c1_certified = wit1_ok and (not sat1_cad) and (not sat1_glu)

    # 2. C_7^2 = 10
    pts2 = [(a, b) for a in range(7) for b in range(7)]
    edges2 = [
        (i, j)
        for i in range(49)
        for j in range(i + 1, 49)
        if all((pts2[i][t] - pts2[j][t]) % 7 in (0, 1, 6) for t in range(2))
    ]
    cnf2 = [[1]] + [[-(i + 1), -(j + 1)] for (i, j) in edges2]
    cnf2_ge11 = cnf2 + CardEnc.atleast(lits=list(range(1, 50)), bound=11, top_id=49, encoding=EncType.totalizer).clauses
    with Solver(name="cadical195", bootstrap_with=cnf2_ge11) as s:
        sat2_cad = bool(s.solve())
    with Solver(name="glucose42", bootstrap_with=cnf2_ge11) as s:
        sat2_glu = bool(s.solve())
    m2 = cp_model.CpModel()
    x2 = [m2.NewBoolVar(f"v2_{i}") for i in range(49)]
    m2.Add(x2[0] == 1)
    for i, j in edges2:
        m2.Add(x2[i] + x2[j] <= 1)
    m2.Maximize(sum(x2))
    sol2 = cp_model.CpSolver()
    sol2.parameters.num_search_workers = 4
    st2 = sol2.Solve(m2)
    wit2 = [pts2[i] for i in range(49) if sol2.Value(x2[i]) == 1]
    wit2_ok = (
        st2 == cp_model.OPTIMAL
        and len(wit2) == 10
        and all(not all((wit2[i][t] - wit2[j][t]) % 7 in (0, 1, 6) for t in range(2)) for i in range(10) for j in range(i + 1, 10))
    )
    c2_certified = wit2_ok and (not sat2_cad) and (not sat2_glu)

    # 3. C_7^3 = 33
    pts3 = [(a, b, c) for a in range(7) for b in range(7) for c in range(7)]
    edges3 = [
        (i, j)
        for i in range(343)
        for j in range(i + 1, 343)
        if all((pts3[i][t] - pts3[j][t]) % 7 in (0, 1, 6) for t in range(3))
    ]

    def idx3(a: int, b: int, c: int) -> int:
        return (a % 7) * 49 + (b % 7) * 7 + (c % 7)

    m3 = cp_model.CpModel()
    x3 = [m3.NewBoolVar(f"v3_{i}") for i in range(343)]
    m3.Add(x3[0] == 1)
    for a in range(7):
        for b in range(7):
            for c in range(7):
                cl8 = [idx3(a + da, b + db, c + dc) for da in (0, 1) for db in (0, 1) for dc in (0, 1)]
                m3.Add(sum(x3[u] for u in cl8) <= 1)
    if c1_certified:
        for a in range(7):
            for b in range(7):
                m3.Add(sum(x3[idx3(a + da, b + db, c)] for da in (0, 1) for db in (0, 1) for c in range(7)) <= 3)
                m3.Add(sum(x3[idx3(a + da, c, b + db)] for da in (0, 1) for db in (0, 1) for c in range(7)) <= 3)
                m3.Add(sum(x3[idx3(c, a + da, b + db)] for da in (0, 1) for db in (0, 1) for c in range(7)) <= 3)
    if c2_certified:
        for a in range(7):
            m3.Add(sum(x3[idx3(a + da, b, c)] for da in (0, 1) for b in range(7) for c in range(7)) <= 10)
            m3.Add(sum(x3[idx3(b, a + da, c)] for da in (0, 1) for b in range(7) for c in range(7)) <= 10)
            m3.Add(sum(x3[idx3(b, c, a + da)] for da in (0, 1) for b in range(7) for c in range(7)) <= 10)

    a_slices = [[x3[idx3(a, b, c)] for b in range(7) for c in range(7)] for a in range(7)]
    b_slices = [[x3[idx3(a, b, c)] for a in range(7) for c in range(7)] for b in range(7)]
    c_slices = [[x3[idx3(a, b, c)] for a in range(7) for b in range(7)] for c in range(7)]
    m3.Add(sum(a_slices[0]) >= 5)
    for a in range(1, 7):
        m3.Add(sum(a_slices[0]) >= sum(a_slices[a]))
    m3.Add(sum(a_slices[1]) >= sum(a_slices[6]))
    m3.Add(sum(b_slices[1]) + sum(b_slices[2]) + sum(b_slices[3]) >= sum(b_slices[4]) + sum(b_slices[5]) + sum(b_slices[6]))
    m3.Add(sum(c_slices[1]) + sum(c_slices[2]) + sum(c_slices[3]) >= sum(c_slices[4]) + sum(c_slices[5]) + sum(c_slices[6]))

    m3.Maximize(sum(x3))
    sol3 = cp_model.CpSolver()
    sol3.parameters.max_time_in_seconds = 35.0
    sol3.parameters.num_search_workers = 4
    st3 = sol3.Solve(m3)
    st3_name = sol3.StatusName(st3)
    ub3 = int(round(sol3.BestObjectiveBound())) if st3 in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 35
    wit3 = [list(pts3[i]) for i in range(343) if sol3.Value(x3[i]) == 1] if st3 in (cp_model.OPTIMAL, cp_model.FEASIBLE) else []
    wit3_conflicts = 0
    for i in range(len(wit3)):
        for j in range(i + 1, len(wit3)):
            if all((wit3[i][t] - wit3[j][t]) % 7 in (0, 1, 6) for t in range(3)):
                wit3_conflicts += 1
    wit3_valid_33 = (len(wit3) == 33 and wit3_conflicts == 0)
    wit3_sha = hashlib.sha256(json.dumps(sorted(wit3), separators=(",", ":")).encode("utf-8")).hexdigest() if wit3_valid_33 else ""

    cnf3, cnf3_meta = build_clique_cover_slack_atleast_cnf(343, edges3, 34)
    cnf3.append([1])
    top3 = max((abs(lit) for cl in cnf3 for lit in cl), default=343)
    if c1_certified:
        for a in range(7):
            for b in range(7):
                for lits_t1 in (
                    [idx3(a + da, b + db, c) + 1 for da in (0, 1) for db in (0, 1) for c in range(7)],
                    [idx3(a + da, c, b + db) + 1 for da in (0, 1) for db in (0, 1) for c in range(7)],
                    [idx3(c, a + da, b + db) + 1 for da in (0, 1) for db in (0, 1) for c in range(7)],
                ):
                    c_at = CardEnc.atmost(lits=lits_t1, bound=3, top_id=top3, encoding=EncType.seqcounter)
                    top3 = max(top3, c_at.nv)
                    cnf3.extend(c_at.clauses)
    if c2_certified:
        for a in range(7):
            for lits_t2 in (
                [idx3(a + da, b, c) + 1 for da in (0, 1) for b in range(7) for c in range(7)],
                [idx3(b, a + da, c) + 1 for da in (0, 1) for b in range(7) for c in range(7)],
                [idx3(b, c, a + da) + 1 for da in (0, 1) for b in range(7) for c in range(7)],
            ):
                c_at2 = CardEnc.atmost(lits=lits_t2, bound=10, top_id=top3, encoding=EncType.totalizer)
                top3 = max(top3, c_at2.nv)
                cnf3.extend(c_at2.clauses)
    s0_lits = [idx3(0, b, c) + 1 for b in range(7) for c in range(7)]
    c_s0 = CardEnc.atleast(lits=s0_lits, bound=5, top_id=top3, encoding=EncType.totalizer)
    top3 = max(top3, c_s0.nv)
    cnf3.extend(c_s0.clauses)

    sat3_cad_status = "SKIPPED"
    with Solver(name="cadical195", bootstrap_with=cnf3) as sc3:
        sc3.conf_budget(200000)
        r_cad3 = sc3.solve_limited()
        sat3_cad_status = "UNSAT" if r_cad3 is False else ("SAT" if r_cad3 is True else "BUDGET_EXCEEDED")

    cpsat_proved_le_33 = (st3 == cp_model.OPTIMAL and ub3 == 33) or (ub3 <= 33)
    c3_exact_33_certified = bool(c1_certified and c2_certified and wit3_valid_33 and (cpsat_proved_le_33 or sat3_cad_status == "UNSAT"))
    certified_t3_bound = 33 if c3_exact_33_certified else (min(ub3, 35) if c2_certified else 35)

    # 4. Prepare Ramsey frontiers on Modal so alp-bulut spends 0 CPU!
    unres_ver = verify_ramsey_graph_exact(UNRES_SEED)
    deg9_ver = verify_ramsey_graph_exact(DEG9_SEED)
    unres_hitting = compute_exact_hitting_sequence_40(UNRES_SEED)
    unres_z3 = [list(t) for _sc, t in rank_zero_remainder_3tuples(UNRES_SEED)]
    unres_z4_v0 = [list(q) for _sc, _ein, q in rank_zero_remainder_4tuples(UNRES_SEED, require_vertex=0)]
    deg9_z4_all = [list(q) for _sc, _ein, q in rank_zero_remainder_4tuples(DEG9_SEED)]

    return {
        "worker_host": socket.gethostname(),
        "alpha_c7_1": 3 if c1_certified else -1,
        "alpha_c7_2": 10 if c2_certified else -1,
        "alpha_c7_3_witness_size": len(wit3) if wit3_valid_33 else 0,
        "alpha_c7_3_witness_sha256": wit3_sha,
        "alpha_c7_3_witness_codewords": sorted(wit3) if wit3_valid_33 else [],
        "alpha_c7_3_cpsat_status": st3_name,
        "alpha_c7_3_cpsat_upper_bound": ub3,
        "alpha_c7_3_cadical195_ge34_status": sat3_cad_status,
        "alpha_c7_3_clique_cover_meta": cnf3_meta,
        "c1_dual_sat_ge4_unsat": (not sat1_cad and not sat1_glu),
        "c2_dual_sat_ge11_unsat": (not sat2_cad and not sat2_glu),
        "c3_exact_33_certified": c3_exact_33_certified,
        "certified_t3_upper_bound": certified_t3_bound,
        "all_base_capacities_valid": (c1_certified and c2_certified and wit3_valid_33),
        "ramsey_prep": {
            "unres_ver": unres_ver,
            "deg9_ver": deg9_ver,
            "unres_hitting": unres_hitting,
            "unres_z3": unres_z3,
            "unres_z4_v0": unres_z4_v0,
            "deg9_z4_total_count": len(deg9_z4_all),
            "deg9_z4_slice_128_383": deg9_z4_all[128:384],
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def run_worker_1a_shannon_quotient_t3_core(spec: Dict[str, Any]) -> Dict[str, Any]:
    from ortools.sat.python import cp_model

    t0 = time.perf_counter()
    name = str(spec["name"])
    gens = list(spec["generators"])
    t3_bound = int(spec["certified_t3_bound"])
    time_limit = float(spec.get("time_limit_s", 38.0))
    seed = int(spec.get("seed", 2026121816))
    c5_max_m = int(spec.get("c5_max_m", 1650))
    c5_cap = int(spec.get("c5_cap", 6000))

    coords = [decode_c7_5(i) for i in range(N_C7_5)]
    orbit_id = [-1] * N_C7_5
    orbits: List[List[int]] = []
    for idx in range(N_C7_5):
        if orbit_id[idx] != -1:
            continue
        oid = len(orbits)
        seen_set = {idx}
        stack = [idx]
        while stack:
            cur = stack.pop()
            cv = coords[cur]
            for g in gens:
                nxt = encode_c7_5(apply_c7_5_gen(cv, g))
                if nxt not in seen_set:
                    seen_set.add(nxt)
                    stack.append(nxt)
        orb = sorted(seen_set)
        for u in orb:
            orbit_id[u] = oid
        orbits.append(orb)

    hist = Counter(len(o) for o in orbits)
    g_order = max(hist.keys())

    self_free: List[int] = []
    for oid, orb in enumerate(orbits):
        ok = True
        for i in range(len(orb)):
            va = coords[orb[i]]
            for j in range(i + 1, len(orb)):
                if c7_conflict(va, coords[orb[j]]):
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
    if 0 < m <= c5_max_m:
        adj_mask = [0] * m
        for k1 in range(m):
            fp = coords[orbits[self_free[k1]][0]]
            for d0 in (-1, 0, 1):
                a0 = (fp[0] + d0) % 7
                for d1 in (-1, 0, 1):
                    a1 = (fp[1] + d1) % 7
                # Full 243-neighbor expansion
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
            cl_bits = 0
            for u in cl:
                cl_bits |= 1 << u
            for u in cl:
                cov_mask[u] |= cl_bits ^ (1 << u)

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
                c_bits = 0
                for z in cl_t:
                    c_bits |= 1 << z
                for z in cl_t:
                    cov_mask[z] |= c_bits ^ (1 << z)
                uncov = (adj_mask[u] & ~cov_mask[u]) >> (u + 1)

        if c5_cap > 0:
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
                                if d != b and d != c and d != e:
                                    c5_cuts.add(tuple(sorted((a, b, c, d, e))))

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"o_{k}") for k in range(m)]
    weights = [len(orbits[oid]) for oid in self_free]
    for cl in box_cliques:
        model.Add(sum(x[k] for k in cl) <= 1)
    for cl in extra_cliques:
        model.Add(sum(x[k] for k in cl) <= 1)
    for terms in t3_cuts:
        model.Add(sum(coeff * x[k] for (k, coeff) in terms) <= t3_bound)
    for terms in t2_cuts:
        model.Add(sum(coeff * x[k] for (k, coeff) in terms) <= 10)
    for terms in t1_cuts:
        model.Add(sum(coeff * x[k] for (k, coeff) in terms) <= 3)
    for cyc in c5_cuts:
        model.Add(sum(x[k] for k in cyc) <= 2)

    model.Maximize(sum(weights[k] * x[k] for k in range(m)))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    solver.parameters.random_seed = seed
    st = solver.Solve(model)
    st_name = solver.StatusName(st)

    best_lifted = 0
    ub = int(round(solver.BestObjectiveBound())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
    chosen_cws: List[List[int]] = []
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        best_lifted = int(round(solver.ObjectiveValue()))
        for k, oid in enumerate(self_free):
            if solver.Value(x[k]) == 1:
                for v in orbits[oid]:
                    chosen_cws.append(list(coords[v]))

    ver = verify_c7_5_code(chosen_cws) if chosen_cws else {"count": 0, "conflicts": 0, "valid": True, "codewords_sha256": ""}
    return {
        "name": name,
        "worker_host": socket.gethostname(),
        "was_open_in_v15": bool(spec.get("was_open_in_v15", False)),
        "v15_baseline_ub": spec.get("v15_baseline_ub"),
        "group_order_max_orbit": g_order,
        "orbit_size_histogram": {str(k): int(v) for k, v in sorted(hist.items())},
        "total_orbits": len(orbits),
        "valid_orbits": m,
        "box_32_cliques": len(box_cliques),
        "extra_edge_cliques": len(extra_cliques),
        "tube_t3_bound_used": t3_bound,
        "tube_t3_cuts": len(t3_cuts),
        "tube_t2_cuts": len(t2_cuts),
        "tube_t1_cuts": len(t1_cuts),
        "c5_odd_hole_cuts": len(c5_cuts),
        "status": st_name,
        "best_lifted": best_lifted,
        "upper_bound": ub,
        "proved_lt_368": bool(ub > 0 and ub < 368) or (st == cp_model.OPTIMAL and best_lifted < 368),
        "verified_valid": bool(ver["valid"]),
        "verified_conflicts": int(ver["conflicts"]),
        "codewords_sha256": str(ver["codewords_sha256"]),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def _solve_c7_5_cavity_triple_solver(
    slice_label: str,
    fixed: Sequence[Tuple[int, int, int, int, int]],
    all_coords: Sequence[Tuple[int, int, int, int, int]],
) -> Dict[str, Any]:
    from ortools.sat.python import cp_model
    Solver = importlib.import_module("pysat.solvers").Solver

    ts = time.perf_counter()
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

    cand_ids = [i for i in range(N_C7_5) if not blocked[i]]
    cands = [all_coords[i] for i in cand_ids]
    need = 368 - len(fixed)
    m = len(cands)
    id_to_pos = [-1] * N_C7_5
    for pos_i, cid in enumerate(cand_ids):
        id_to_pos[cid] = pos_i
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
    model.Add(sum(xv) >= need)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 10.0
    solver.parameters.num_search_workers = 4
    st = solver.Solve(model)
    st_name = solver.StatusName(st)

    witness_368: Optional[Dict[str, Any]] = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        picked = [list(cands[i]) for i in range(m) if solver.Value(xv[i]) == 1]
        full_code = [list(t) for t in fixed] + picked
        ver = verify_c7_5_code(full_code)
        if ver["valid"] and ver["count"] >= 368:
            witness_368 = {"verification": ver, "codewords": full_code}

    cnf, cnf_meta = build_clique_cover_slack_atleast_cnf(m, edges, need)
    pysat_check: Dict[str, Any] = {}
    for eng in ("cadical195", "glucose42"):
        te = time.perf_counter()
        with Solver(name=eng, bootstrap_with=cnf) as s:
            s.conf_budget(250000)
            sat_res = s.solve_limited()
            if sat_res is True:
                model_lits = set(int(x) for x in (s.get_model() or []) if int(x) > 0)
                picked_sat = [list(cands[i]) for i in range(m) if (i + 1) in model_lits]
                full_sat = [list(t) for t in fixed] + picked_sat
                ver_sat = verify_c7_5_code(full_sat)
                if ver_sat["valid"] and ver_sat["count"] >= 368 and witness_368 is None:
                    witness_368 = {"verification": ver_sat, "codewords": full_sat}
        st_str = "SAT" if sat_res is True else ("UNSAT" if sat_res is False else "BUDGET_LIMIT")
        pysat_check[eng] = {"status": st_str, "elapsed_s": round(time.perf_counter() - te, 4)}

    triple_unsat = (
        st_name == "INFEASIBLE"
        and pysat_check.get("cadical195", {}).get("status") == "UNSAT"
        and pysat_check.get("glucose42", {}).get("status") == "UNSAT"
    )
    return {
        "slice_label": slice_label,
        "fixed_count": len(fixed),
        "need_in_cavity": need,
        "full_space_candidates": m,
        "conflict_edges": len(edges),
        "clique_cover_selectors": cnf_meta["cliques"],
        "clique_cover_slack": cnf_meta["slack"],
        "cpsat_status": st_name,
        "pysat_crosscheck": pysat_check,
        "triple_solver_unsat": triple_unsat,
        "found_368_witness": witness_368,
        "elapsed_s": round(time.perf_counter() - ts, 3),
    }


def run_worker_1b_shannon_cavities_and_basins_core(spec: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    kind = str(spec["kind"])
    all_coords = [decode_c7_5(i) for i in range(N_C7_5)]
    seed_tuples = [tuple(cw) for cw in SEED_367_RAW]

    if kind == "quintic_gap_and_3to4_basins":
        fixed_q = [t for t in seed_tuples if eval_sextic_or_quintic_form("quintic_diff_5th", t) not in (0, 3)]
        q_res = _solve_c7_5_cavity_triple_solver("quintic_diff_5th_R03_v15_gap_closure", fixed_q, all_coords)
        basin_audits = []
        for b_item in spec["basins"]:
            cws = [list(decode_c7_5(int(eid))) for eid in b_item["encoded_ids"]]
            aud = audit_all_8171255_triples_3to4_local_opt(cws)
            basin_audits.append({"basin_label": b_item["label"], "expected_lee_hash": b_item["lee_spectrum_hash"], **aud})
        return {
            "kind": kind,
            "worker_host": socket.gethostname(),
            "quintic_gap_closure": q_res,
            "basin_3to4_audits": basin_audits,
            "elapsed_s": round(time.perf_counter() - t0, 3),
        }

    if kind == "3to4_basins_only":
        basin_audits = []
        for b_item in spec["basins"]:
            cws = [list(decode_c7_5(int(eid))) for eid in b_item["encoded_ids"]]
            aud = audit_all_8171255_triples_3to4_local_opt(cws)
            basin_audits.append({"basin_label": b_item["label"], "expected_lee_hash": b_item["lee_spectrum_hash"], **aud})
        return {
            "kind": kind,
            "worker_host": socket.gethostname(),
            "basin_3to4_audits": basin_audits,
            "elapsed_s": round(time.perf_counter() - t0, 3),
        }

    if kind == "cross_basin_pairs":
        slices = []
        for pair in spec["pairs"]:
            ca = [decode_c7_5(int(eid)) for eid in pair["a_ids"]]
            cb_raw = [decode_c7_5(int(eid)) for eid in pair["b_ids"]]
            shift_counts = Counter(
                tuple((u[d] - v[d]) % 7 for d in range(5))
                for u in ca
                for v in cb_raw
            )
            best_shift, max_overlap = max(shift_counts.items(), key=lambda kv: (kv[1], kv[0]))
            cb_shifted = {tuple((v[d] + best_shift[d]) % 7 for d in range(5)) for v in cb_raw}
            core = [u for u in ca if u in cb_shifted]
            diff_a = [u for u in ca if u not in cb_shifted]
            diff_b = [w for w in cb_shifted if w not in set(ca)]
            ranked_diff_a = sorted(
                diff_a,
                key=lambda u: (min((lee_l1_dist(u, w) for w in diff_b), default=99), u),
            )
            excavate_k = min(len(ranked_diff_a), 122)
            fixed = core + ranked_diff_a[excavate_k:]
            lbl = f"cross_{pair['a_label']}_x_{pair['b_label']}_aligned_ov{max_overlap}_exc{excavate_k}"
            s_res = _solve_c7_5_cavity_triple_solver(lbl, fixed, all_coords)
            s_res["optimal_shift_z7_5"] = list(best_shift)
            s_res["aligned_core_overlap"] = int(max_overlap)
            s_res["symdiff_a_minus_b_count"] = len(diff_a)
            slices.append(s_res)
        return {
            "kind": kind,
            "worker_host": socket.gethostname(),
            "slices": slices,
            "triple_unsat_count": sum(1 for s in slices if s["triple_solver_unsat"]),
            "elapsed_s": round(time.perf_counter() - t0, 3),
        }

    if kind == "sextic_forms":
        slices = []
        for form_name in spec["form_names"]:
            for res_set in ((0, 1), (2, 3), (4, 5), (0, 6)):
                fixed = [t for t in seed_tuples if eval_sextic_or_quintic_form(form_name, t) not in res_set]
                lbl = f"{form_name}_R{res_set[0]}{res_set[1]}"
                s_res = _solve_c7_5_cavity_triple_solver(lbl, fixed, all_coords)
                s_res["form_name"] = form_name
                s_res["residues"] = list(res_set)
                slices.append(s_res)
        return {
            "kind": kind,
            "worker_host": socket.gethostname(),
            "slices": slices,
            "triple_unsat_count": sum(1 for s in slices if s["triple_solver_unsat"]),
            "elapsed_s": round(time.perf_counter() - t0, 3),
        }

    raise ValueError(f"Unsupported 1B kind: {kind}")


def run_worker_2a_ramsey_unres17_3v_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    masks = [int(x) for x in payload["adj_masks"]]
    triples = [(int(t[0]), int(t[1]), int(t[2])) for t in payload["triples"]]
    max_deg_cap = int(payload["max_deg_cap"])
    threshold = int(payload["threshold"])
    compute_exact_v0_min = bool(payload.get("compute_exact_v0_min", False))
    n = len(masks)

    improved_witnesses: List[Dict[str, Any]] = []
    overcap_pruned = 0
    c9_sum_pruned = 0
    max_pool_size = 0
    v0_exact_repairs: List[Dict[str, Any]] = []

    for u_del, v_del, w_del in triples:
        verts = [x for x in range(n) if x not in (u_del, v_del, w_del)]
        m = len(verts)
        m37 = [0] * m
        for i, vi in enumerate(verts):
            for j, vj in enumerate(verts):
                if (masks[vi] >> vj) & 1:
                    m37[i] |= 1 << j
        rem = [max_deg_cap - m37[i].bit_count() for i in range(m)]
        if any(r < 0 for r in rem):
            overcap_pruned += 1
            continue

        act = [i for i in range(m) if rem[i] > 0]
        k_act = len(act)
        rem1_mask = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 1)
        rem2_mask = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 2)
        adj_act = [0] * k_act
        for ai, i in enumerate(act):
            for aj, j in enumerate(act):
                if (m37[i] >> j) & 1:
                    adj_act[ai] |= 1 << aj
        all_a = (1 << k_act) - 1
        na_a = [((all_a ^ adj_act[i]) & ~((1 << (i + 1)) - 1)) for i in range(k_act)]

        i9_list = enumerate_indep_sets_bitmask(m37, 9, cutoff=50000)
        n9 = len(i9_list)
        hit9_by = [0] * k_act
        for idx_s, sm in enumerate(i9_list):
            bit = 1 << idx_s
            for ai, oi in enumerate(act):
                if (sm >> oi) & 1:
                    hit9_by[ai] |= bit

        is_v0_exact = compute_exact_v0_min and (0 in (u_del, v_del, w_del))
        cand_cap = 500 if is_v0_exact else threshold

        raw_cands: List[Tuple[int, int, int]] = []

        def enum_cands(cand: int, sz: int, cur: int, h9: int) -> None:
            c9_val = n9 - h9.bit_count()
            if c9_val < cand_cap:
                raw_cands.append((c9_val, sz, cur))
            if sz == max_deg_cap:
                return
            c = cand
            while c:
                lsb = c & -c
                vi = lsb.bit_length() - 1
                c ^= lsb
                enum_cands(c & na_a[vi], sz + 1, cur | lsb, h9 | hit9_by[vi])

        enum_cands(all_a, 0, 0, 0)
        cnt_lt_thr = sum(1 for c in raw_cands if c[0] < threshold)
        if cnt_lt_thr > max_pool_size:
            max_pool_size = cnt_lt_thr
        if not raw_cands:
            c9_sum_pruned += 1
            continue
        raw_cands.sort(key=lambda x: (x[0], -x[1]))
        if not is_v0_exact and 3 * raw_cands[0][0] >= threshold:
            c9_sum_pruned += 1
            continue

        i8_list = enumerate_indep_sets_bitmask(m37, 8, cutoff=100000)
        n8 = len(i8_list)
        hit8_by = [0] * k_act
        for idx_s, sm in enumerate(i8_list):
            bit = 1 << idx_s
            for ai, oi in enumerate(act):
                if (sm >> oi) & 1:
                    hit8_by[ai] |= bit

        cands_all: List[Tuple[int, int, int, int]] = []
        for c9_val, sz, cur in raw_cands:
            h8 = 0
            cm = cur
            while cm:
                lsb = cm & -cm
                vi = lsb.bit_length() - 1
                cm ^= lsb
                h8 |= hit8_by[vi]
            cands_all.append((c9_val, sz, cur, h8))

        cands_thr = [c for c in cands_all if c[0] < threshold]
        if cands_thr and 3 * cands_thr[0][0] < threshold:
            for _b_name, (e_uv, e_uw, e_vw) in TOPOLOGIES_3V_7:
                cu = [c for c in cands_thr if c[1] <= max_deg_cap - (e_uv + e_uw)]
                cv = [c for c in cands_thr if c[1] <= max_deg_cap - (e_uv + e_vw)]
                cw = [c for c in cands_thr if c[1] <= max_deg_cap - (e_uw + e_vw)]
                if not cu or not cv or not cw:
                    continue
                min_v, min_w = cv[0][0], cw[0][0]
                uv_f = all_a if e_uv else rem1_mask
                uw_f = all_a if e_uw else rem1_mask
                vw_f = all_a if e_vw else rem1_mask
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
                        p_uv = c9u + c9v + (0 if e_uv else (n8 - (h8u | h8v).bit_count()))
                        if p_uv + min_w >= threshold:
                            continue
                        fw = (mu & uw_f) | (mv & vw_f) | (mu & mv & rem2_mask)
                        for c9w, _, mw, h8w in cw:
                            if p_uv + c9w >= threshold:
                                break
                            if mw & fw:
                                continue
                            tot = p_uv + c9w
                            if not e_uw:
                                tot += n8 - (h8u | h8w).bit_count()
                                if tot >= threshold:
                                    continue
                            if not e_vw:
                                tot += n8 - (h8v | h8w).bit_count()
                                if tot >= threshold:
                                    continue
                            if is_e0:
                                tot += _count_induced_ik_excluding(m37, act, mu | mv | mw, 7)
                                if tot >= threshold:
                                    continue
                            g_new = reconstruct_3v_graph(
                                masks, (u_del, v_del, w_del), verts, act, (e_uv, e_uw, e_vw), mu, mv, mw
                            )
                            ver = verify_ramsey_graph_exact(g_new)
                            if ver["ok"] and ver["triangles"] == 0 and ver["max_deg"] <= max_deg_cap and ver["exact_I10"] < threshold:
                                improved_witnesses.append(
                                    {
                                        "triple": [u_del, v_del, w_del],
                                        "edges_T": [e_uv, e_uw, e_vw],
                                        "verification": ver,
                                        "adj_masks": g_new,
                                    }
                                )

        if is_v0_exact:
            best_val = 400
            best_top = ""
            best_edges = (0, 0, 0)
            best_act = (0, 0, 0)
            for b_name, (e_uv, e_uw, e_vw) in TOPOLOGIES_3V_7:
                cu = [c for c in cands_all if c[1] <= max_deg_cap - (e_uv + e_uw)]
                cv = [c for c in cands_all if c[1] <= max_deg_cap - (e_uv + e_vw)]
                cw = [c for c in cands_all if c[1] <= max_deg_cap - (e_uw + e_vw)]
                if not cu or not cv or not cw:
                    continue
                min_v, min_w = cv[0][0], cw[0][0]
                uv_f = all_a if e_uv else rem1_mask
                uw_f = all_a if e_uw else rem1_mask
                vw_f = all_a if e_vw else rem1_mask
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
                        p_uv = c9u + c9v + (0 if e_uv else (n8 - (h8u | h8v).bit_count()))
                        if p_uv + min_w >= best_val:
                            continue
                        fw = (mu & uw_f) | (mv & vw_f) | (mu & mv & rem2_mask)
                        for c9w, _, mw, h8w in cw:
                            if p_uv + c9w >= best_val:
                                break
                            if mw & fw:
                                continue
                            tot = p_uv + c9w
                            if not e_uw:
                                tot += n8 - (h8u | h8w).bit_count()
                                if tot >= best_val:
                                    continue
                            if not e_vw:
                                tot += n8 - (h8v | h8w).bit_count()
                                if tot >= best_val:
                                    continue
                            if is_e0:
                                tot += _count_induced_ik_excluding(m37, act, mu | mv | mw, 7)
                                if tot >= best_val:
                                    continue
                            best_val = tot
                            best_top = b_name
                            best_edges = (e_uv, e_uw, e_vw)
                            best_act = (mu, mv, mw)
            g_rep = reconstruct_3v_graph(
                masks, (u_del, v_del, w_del), verts, act, best_edges, best_act[0], best_act[1], best_act[2]
            )
            ver_rep = verify_ramsey_graph_exact(g_rep)
            v0_exact_repairs.append(
                {
                    "triple": [u_del, v_del, w_del],
                    "best_topology": best_top,
                    "exact_min_deg9_I10": best_val,
                    "verified_exact_I10": ver_rep["exact_I10"],
                    "verified_max_deg": ver_rep["max_deg"],
                    "verified_triangles": ver_rep["triangles"],
                    "witness_sha256": ver_rep["sha256"],
                }
            )

    return {
        "shard_id": shard_id,
        "worker_host": socket.gethostname(),
        "max_deg_cap": max_deg_cap,
        "threshold": threshold,
        "triples_checked": len(triples),
        "overcap_outside_T_pruned": overcap_pruned,
        "c9_sum_pruned": c9_sum_pruned,
        "max_pool_c9_lt_threshold": max_pool_size,
        "improved_count": len(improved_witnesses),
        "improved_witnesses": improved_witnesses,
        "v0_exact_deg9_repairs": v0_exact_repairs,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def run_worker_2b_ramsey_4v_s4_shard_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    family = str(payload["family"])
    masks = [int(x) for x in payload["adj_masks"]]
    quads = [(int(q[0]), int(q[1]), int(q[2]), int(q[3])) for q in payload["quads"]]
    threshold = int(payload.get("threshold", 20))
    max_deg_cap = int(payload.get("max_deg_cap", 9))
    n = len(masks)

    lt_witnesses: List[Dict[str, Any]] = []
    max_pool_size = 0
    overcap_pruned = 0
    c9_pruned = 0

    for q in quads:
        verts = [x for x in range(n) if x not in q]
        m = len(verts)
        m36 = [0] * m
        for i, vi in enumerate(verts):
            for j, vj in enumerate(verts):
                if (masks[vi] >> vj) & 1:
                    m36[i] |= 1 << j
        rem = [max_deg_cap - m36[i].bit_count() for i in range(m)]
        if any(r < 0 for r in rem):
            overcap_pruned += 1
            continue
        act = [i for i in range(m) if rem[i] > 0]
        k_act = len(act)
        rem1 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 1)
        rem2 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 2)
        rem3 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 3)

        adj_act = [0] * k_act
        for ai, i in enumerate(act):
            for aj, j in enumerate(act):
                if (m36[i] >> j) & 1:
                    adj_act[ai] |= 1 << aj
        all_a = (1 << k_act) - 1
        na_a = [((all_a ^ adj_act[i]) & ~((1 << (i + 1)) - 1)) for i in range(k_act)]

        i9 = enumerate_indep_sets_bitmask(m36, 9, cutoff=50000)
        n9 = len(i9)
        hit9 = [0] * k_act
        for idx_s, sm in enumerate(i9):
            bit = 1 << idx_s
            for ai, oi in enumerate(act):
                if (sm >> oi) & 1:
                    hit9[ai] |= bit

        raw: List[Tuple[int, int, int]] = []

        def enum_lt(cand: int, sz: int, cur: int, h9: int) -> None:
            c9 = n9 - h9.bit_count()
            if c9 < threshold:
                raw.append((c9, sz, cur))
            if sz == max_deg_cap:
                return
            c = cand
            while c:
                lsb = c & -c
                vi = lsb.bit_length() - 1
                c ^= lsb
                enum_lt(c & na_a[vi], sz + 1, cur | lsb, h9 | hit9[vi])

        enum_lt(all_a, 0, 0, 0)
        if len(raw) > max_pool_size:
            max_pool_size = len(raw)
        raw.sort(key=lambda x: (x[0], -x[1]))
        if not raw or 4 * raw[0][0] >= threshold:
            c9_pruned += 1
            continue

        i8 = enumerate_indep_sets_bitmask(m36, 8, cutoff=100000)
        n8 = len(i8)
        hit8 = [0] * k_act
        for idx_s, sm in enumerate(i8):
            bit = 1 << idx_s
            for ai, oi in enumerate(act):
                if (sm >> oi) & 1:
                    hit8[ai] |= bit
        cands: List[Tuple[int, int, int, int]] = []
        for c9, sz, cur in raw:
            h8 = 0
            cm = cur
            while cm:
                lsb = cm & -cm
                vi = lsb.bit_length() - 1
                cm ^= lsb
                h8 |= hit8[vi]
            cands.append((c9, sz, cur, h8))

        for oname, edges, _mult in S4_ORBITS_4V:
            eset = {(min(a, b), max(a, b)) for a, b in edges}
            degs = [sum(1 for a, b in eset if a == x or b == x) for x in range(4)]
            pools = [[c for c in cands if c[1] <= max_deg_cap - degs[x]] for x in range(4)]
            if any(not p for p in pools):
                continue
            mins = [p[0][0] for p in pools]
            e01 = (0, 1) in eset
            e02 = (0, 2) in eset
            e03 = (0, 3) in eset
            e12 = (1, 2) in eset
            e13 = (1, 3) in eset
            e23 = (2, 3) in eset
            indep_triples = [
                (a, b, c)
                for a, b, c in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
                if (a, b) not in eset and (a, c) not in eset and (b, c) not in eset
            ]
            is_4k1 = len(eset) == 0

            for i0, (c0, _, m0, h0) in enumerate(pools[0]):
                if c0 + mins[1] + mins[2] + mins[3] >= threshold:
                    break
                for i1, (c1, _, m1, h1) in enumerate(pools[1]):
                    if c0 + c1 + mins[2] + mins[3] >= threshold:
                        break
                    if (e01 and (m0 & m1)) or (m0 & m1 & rem1):
                        continue
                    if oname in ("4K1", "K2_plus_2K1", "2K2") and i1 < i0:
                        continue
                    p01 = c0 + c1 + (0 if e01 else (n8 - (h0 | h1).bit_count()))
                    if p01 + mins[2] + mins[3] >= threshold:
                        continue
                    m01_both = m0 & m1
                    for i2, (c2, _, m2, h2) in enumerate(pools[2]):
                        if p01 + c2 + mins[3] >= threshold:
                            break
                        if (e02 and (m0 & m2)) or (e12 and (m1 & m2)):
                            continue
                        if ((m0 | m1) & m2 & rem1) or (m01_both & m2 & rem2):
                            continue
                        if oname in ("4K1", "P3_plus_K1", "K1_3_claw") and i2 < i1:
                            continue
                        p012 = p01 + c2
                        if not e02:
                            p012 += n8 - (h0 | h2).bit_count()
                        if p012 + mins[3] >= threshold:
                            continue
                        if not e12:
                            p012 += n8 - (h1 | h2).bit_count()
                        if p012 + mins[3] >= threshold:
                            continue
                        if (0, 1, 2) in indep_triples:
                            p012 += _count_induced_ik_excluding(m36, act, m0 | m1 | m2, 7)
                            if p012 + mins[3] >= threshold:
                                continue
                        m_atleast1 = m0 | m1 | m2
                        m_atleast2 = (m0 & m1) | (m0 & m2) | (m1 & m2)
                        m_all3 = m0 & m1 & m2
                        for i3, (c3, _, m3, h3) in enumerate(pools[3]):
                            if p012 + c3 >= threshold:
                                break
                            if (e03 and (m0 & m3)) or (e13 and (m1 & m3)) or (e23 and (m2 & m3)):
                                continue
                            if (
                                (m_atleast1 & m3 & rem1)
                                or (m_atleast2 & m3 & rem2)
                                or (m_all3 & m3 & rem3)
                            ):
                                continue
                            if oname in ("4K1", "K1_3_claw", "K2_plus_2K1", "2K2") and i3 < i2:
                                continue
                            tot = p012 + c3
                            if not e03:
                                tot += n8 - (h0 | h3).bit_count()
                                if tot >= threshold:
                                    continue
                            if not e13:
                                tot += n8 - (h1 | h3).bit_count()
                                if tot >= threshold:
                                    continue
                            if not e23:
                                tot += n8 - (h2 | h3).bit_count()
                                if tot >= threshold:
                                    continue
                            ms = (m0, m1, m2, m3)
                            ok_tri = True
                            for a, b, c in indep_triples:
                                if c == 3:
                                    tot += _count_induced_ik_excluding(m36, act, ms[a] | ms[b] | ms[c], 7)
                                    if tot >= threshold:
                                        ok_tri = False
                                        break
                            if not ok_tri:
                                continue
                            if is_4k1:
                                tot += _count_induced_ik_excluding(m36, act, m0 | m1 | m2 | m3, 6)
                                if tot >= threshold:
                                    continue
                            g4 = reconstruct_4v_graph(masks, q, verts, act, edges, (m0, m1, m2, m3))
                            ver4 = verify_ramsey_graph_exact(g4)
                            if ver4["ok"] and ver4["triangles"] == 0 and ver4["max_deg"] <= max_deg_cap and ver4["exact_I10"] < threshold:
                                lt_witnesses.append(
                                    {
                                        "quad": list(q),
                                        "orbit": oname,
                                        "exact_I10": ver4["exact_I10"],
                                        "verification": ver4,
                                        "adj_masks": g4,
                                    }
                                )

    return {
        "shard_id": shard_id,
        "family": family,
        "worker_host": socket.gethostname(),
        "quads_checked": len(quads),
        "labeled_topologies_per_quad": 41,
        "total_quad_topology_subproblems": len(quads) * 41,
        "overcap_pruned": overcap_pruned,
        "c9_pruned": c9_pruned,
        "max_pool_c9_lt_threshold": max_pool_size,
        "improved_count": len(lt_witnesses),
        "improved_witnesses": lt_witnesses,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def run_worker_2c_ramsey_guided_tabu_cpsat_polish_core(spec: Dict[str, Any]) -> Dict[str, Any]:
    from ortools.sat.python import cp_model

    t0 = time.perf_counter()
    label = str(spec["label"])
    seed_val = int(spec["seed"])
    max_deg_cap = int(spec["max_deg_cap"])
    tabu_budget_s = float(spec.get("tabu_budget_s", 10.0))
    cpsat_budget_s = float(spec.get("cpsat_budget_s", 10.0))
    rng = random.Random(seed_val)

    cur = [int(x) for x in spec["adj_masks"]]
    n = len(cur)

    for u in range(n):
        while cur[u].bit_count() > max_deg_cap:
            nbrs = [v for v in range(n) if (cur[u] >> v) & 1]
            v_drop = max(nbrs, key=lambda v: cur[v].bit_count())
            cur[u] ^= 1 << v_drop
            cur[v_drop] ^= 1 << u

    cur_i10 = enumerate_indep_sets_bitmask(cur, 10, cutoff=2000)
    best_masks = list(cur)
    best_score = len(cur_i10)
    tabu_until: Dict[Tuple[int, int], int] = {}
    step = 0
    t_tabu_end = time.perf_counter() + tabu_budget_s

    while time.perf_counter() < t_tabu_end and best_score > 0:
        step += 1
        if not cur_i10:
            best_masks = list(cur)
            best_score = 0
            break
        target_s = cur_i10[rng.randrange(len(cur_i10))]
        s_verts = [v for v in range(n) if (target_s >> v) & 1]
        cand_pairs = [(s_verts[i], s_verts[j]) for i in range(10) for j in range(i + 1, 10)]
        rng.shuffle(cand_pairs)

        moved = False
        for u, v in cand_pairs[:14]:
            e_key = (u, v) if u < v else (v, u)
            if tabu_until.get(e_key, 0) > step:
                continue
            common_uv = cur[u] & cur[v]
            if common_uv.bit_count() > 1:
                continue
            drops: List[Tuple[int, int]] = []
            if common_uv:
                w_tri = (common_uv & -common_uv).bit_length() - 1
                drops.append((u, w_tri) if rng.random() < 0.5 else (v, w_tri))
            du_after = cur[u].bit_count() + 1 - sum(1 for a, b in drops if a == u or b == u)
            if du_after > max_deg_cap:
                nu = [w for w in range(n) if ((cur[u] >> w) & 1) and (u, w) not in drops and (w, u) not in drops]
                if not nu:
                    continue
                drops.append((u, rng.choice(nu)))
            dv_after = cur[v].bit_count() + 1 - sum(1 for a, b in drops if a == v or b == v)
            if dv_after > max_deg_cap:
                nv = [w for w in range(n) if ((cur[v] >> w) & 1) and (v, w) not in drops and (w, v) not in drops]
                if not nv:
                    continue
                drops.append((v, rng.choice(nv)))

            for a, b in drops:
                cur[a] ^= 1 << b
                cur[b] ^= 1 << a
            cur[u] |= 1 << v
            cur[v] |= 1 << u

            nxt_i10 = enumerate_indep_sets_bitmask(cur, 10, cutoff=max(best_score + 45, 90))
            accept = (len(nxt_i10) <= len(cur_i10) + 4) or (rng.random() < 0.08)
            if accept:
                cur_i10 = nxt_i10
                tabu_until[e_key] = step + 18
                if len(cur_i10) < best_score:
                    best_score = len(cur_i10)
                    best_masks = list(cur)
                moved = True
                break
            cur[u] ^= 1 << v
            cur[v] ^= 1 << u
            for a, b in drops:
                cur[a] |= 1 << b
                cur[b] |= 1 << a

        if not moved and step % 25 == 0:
            cur = list(best_masks)
            cur_i10 = enumerate_indep_sets_bitmask(cur, 10, cutoff=2000)

    best_i10_list = enumerate_indep_sets_bitmask(best_masks, 10, cutoff=2000)
    freq = [sum(1 for s in best_i10_list if (s >> v) & 1) for v in range(n)]
    q4 = sorted(sorted(range(n), key=lambda v: (-freq[v], v))[:4])
    q_set = set(q4)
    q_mask = sum(1 << v for v in q4)
    rem_vs = [v for v in range(n) if v not in q_set]
    sub36 = [0] * len(rem_vs)
    for i, u in enumerate(rem_vs):
        for j, w in enumerate(rem_vs):
            if (best_masks[u] >> w) & 1:
                sub36[i] |= 1 << j
    i10_outside = len(enumerate_indep_sets_bitmask(sub36, 10, cutoff=2000))

    cpsat_st_name = "SKIPPED"
    if best_score > 0 and i10_outside < best_score:
        model = cp_model.CpModel()
        free_pairs = [(u, v) for u in range(n) for v in range(u + 1, n) if (u in q_set or v in q_set)]
        evar = {p: model.NewBoolVar(f"e_{p[0]}_{p[1]}") for p in free_pairs}

        def get_e(u: int, v: int) -> Any:
            if u > v:
                u, v = v, u
            return evar[(u, v)] if (u, v) in evar else ((best_masks[u] >> v) & 1)

        for u in range(n):
            inc = [get_e(u, v) for v in range(n) if v != u]
            model.Add(sum(inc) >= 5)
            model.Add(sum(inc) <= max_deg_cap)

        seen_tri: Set[Tuple[int, int, int]] = set()
        for u in q4:
            for v in range(n):
                if v == u:
                    continue
                for w in range(v + 1, n):
                    if w == u:
                        continue
                    tri = tuple(sorted((u, v, w)))
                    if tri in seen_tri:
                        continue
                    seen_tri.add(tri)
                    eab, eac, ebc = get_e(tri[0], tri[1]), get_e(tri[0], tri[2]), get_e(tri[1], tri[2])
                    if (isinstance(eab, int) and eab == 0) or (isinstance(eac, int) and eac == 0) or (isinstance(ebc, int) and ebc == 0):
                        continue
                    model.Add(eab + eac + ebc <= 2)

        slacks = []
        seen_s: Set[int] = set()
        for sm in enumerate_indep_sets_bitmask(sub36, 9, cutoff=25000):
            full9 = 0
            for idx_r, rv in enumerate(rem_vs):
                if (sm >> idx_r) & 1:
                    full9 |= 1 << rv
            for qv in q4:
                s10 = full9 | (1 << qv)
                if s10 in seen_s:
                    continue
                vs = [v for v in range(n) if (s10 >> v) & 1]
                fes = []
                skip_s = False
                for ia in range(10):
                    for ib in range(ia + 1, 10):
                        ev = get_e(vs[ia], vs[ib])
                        if isinstance(ev, int):
                            if ev == 1:
                                skip_s = True
                                break
                        else:
                            fes.append(ev)
                    if skip_s:
                        break
                if not skip_s:
                    seen_s.add(s10)
                    xi = model.NewBoolVar(f"xi_{len(slacks)}")
                    model.Add(xi + sum(fes) >= 1)
                    slacks.append(xi)

        model.Minimize(sum(slacks))
        cp = cp_model.CpSolver()
        cp.parameters.max_time_in_seconds = cpsat_budget_s
        cp.parameters.num_search_workers = 4
        st = cp.Solve(model)
        cpsat_st_name = cp.StatusName(st)
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            cand_g = [best_masks[u] & ~q_mask for u in range(n)]
            for qv in q4:
                cand_g[qv] = 0
            for (u, v), var in evar.items():
                if cp.Value(var) == 1:
                    cand_g[u] |= 1 << v
                    cand_g[v] |= 1 << u
            ver_c = verify_ramsey_graph_exact(cand_g)
            if ver_c["ok"] and ver_c["triangles"] == 0 and ver_c["max_deg"] <= max_deg_cap and ver_c["exact_I10"] < best_score:
                best_score = ver_c["exact_I10"]
                best_masks = cand_g

    final_ver = verify_ramsey_graph_exact(best_masks)
    return {
        "label": label,
        "worker_host": socket.gethostname(),
        "seed": seed_val,
        "max_deg_cap": max_deg_cap,
        "tabu_steps": step,
        "polish_quad": q4,
        "polish_i10_outside": i10_outside,
        "cpsat_polish_status": cpsat_st_name,
        "best_verification": final_ver,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


if modal is not None:
    app = modal.App(APP_NAME)
    image = modal.Image.debian_slim(python_version="3.11").pip_install(
        "ortools==9.11.4210",
        "python-sat==1.8.dev14",
    )

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_worker_0_base_capacities() -> Dict[str, Any]:
        return run_worker_0_base_capacities_and_frontier_prep_core()

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_worker_1a_shannon_quotient(spec: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_1a_shannon_quotient_t3_core(spec)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_worker_1b_shannon_cavities(spec: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_1b_shannon_cavities_and_basins_core(spec)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_worker_2a_ramsey_unres17_3v(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_2a_ramsey_unres17_3v_core(payload)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_worker_2b_ramsey_4v_s4(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_2b_ramsey_4v_s4_shard_core(payload)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_worker_2c_ramsey_tabu_cpsat(spec: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_2c_ramsey_guided_tabu_cpsat_polish_core(spec)


def query_single_call_modal_billing(today_str: str) -> Dict[str, Any]:
    """Query monthly and daily Modal billing in a SINGLE subprocess call to minimize client latency."""
    exe = resolve_modal_cli_binary()
    if exe is None:
        return {"ok": False, "month_nano": 0, "day_nano": 0, "month_usd": 0.0, "day_usd": 0.0, "entries": 0}
    try:
        proc = subprocess.run(
            [exe, "billing", "report", "--for", "this month", "--json"],
            capture_output=True,
            text=True,
            timeout=25,
            check=False,
        )
        if proc.returncode != 0:
            return {"ok": False, "month_nano": 0, "day_nano": 0, "month_usd": 0.0, "day_usd": 0.0, "entries": 0}
        rows = json.loads(proc.stdout)
        m_nano = 0
        d_nano = 0
        for r in rows:
            if isinstance(r, dict) and r.get("cost") is not None:
                c_nano = decimal_usd_to_nano_usd(r["cost"])
                m_nano += c_nano
                if str(r.get("interval_start", "")).startswith(today_str):
                    d_nano += c_nano
        return {
            "ok": True,
            "month_nano": m_nano,
            "day_nano": d_nano,
            "month_usd": round(m_nano / float(NANO_USD_PER_USD), 8),
            "day_usd": round(d_nano / float(NANO_USD_PER_USD), 8),
            "entries": len(rows),
        }
    except Exception as exc:
        return {"ok": False, "error": str(exc), "month_nano": 0, "day_nano": 0, "month_usd": 0.0, "day_usd": 0.0, "entries": 0}


def load_v40_7_nonisomorphic_367_basins() -> List[Dict[str, Any]]:
    b0_ids = sorted(encode_c7_5(cw) for cw in SEED_367_RAW)
    basins: List[Dict[str, Any]] = [
        {"label": "B0_seed367", "lee_spectrum_hash": "d1601b8421db8609", "encoded_ids": b0_ids}
    ]
    for root in (ERDOS_WS_DIR, ERDOS_GIT_DIR):
        v40_path = root / "colab-tanik-20261218-v40-faruki985310.json"
        if v40_path.is_file():
            doc = json.loads(v40_path.read_text(encoding="utf-8"))
            harvested = doc.get("shannon_c7_5", {}).get("newly_harvested_distinct_367_witnesses_kanitli", [])
            for idx, item in enumerate(harvested):
                basins.append(
                    {
                        "label": f"H{idx}_v40_{str(item['lee_spectrum_hash'])[:8]}",
                        "lee_spectrum_hash": str(item["lee_spectrum_hash"]),
                        "encoded_ids": sorted(int(x) for x in item["encoded_ids"]),
                    }
                )
            break
    return basins


def build_w1a_subgroup_specs(certified_t3_bound: int) -> List[Dict[str, Any]]:
    return [
        {
            "name": "B5_D5_pure_pent_no_neg_order10_t3_c5",
            "was_open_in_v15": True,
            "v15_baseline_ub": 426,
            "generators": [
                {"kind": "perm", "perm": [1, 2, 3, 4, 0]},
                {"kind": "perm", "perm": [4, 3, 2, 1, 0]},
            ],
            "certified_t3_bound": certified_t3_bound,
            "time_limit_s": 38.0,
            "seed": 2026121880,
            "c5_max_m": 1650,
            "c5_cap": 7000,
        },
        {
            "name": "B5_A4_pure_on0123_no_neg_order12_t3_c5",
            "was_open_in_v15": True,
            "v15_baseline_ub": 465,
            "generators": [
                {"kind": "perm", "perm": [1, 2, 0, 3, 4]},
                {"kind": "perm", "perm": [1, 0, 3, 2, 4]},
            ],
            "certified_t3_bound": certified_t3_bound,
            "time_limit_s": 38.0,
            "seed": 2026121881,
            "c5_max_m": 1650,
            "c5_cap": 7000,
        },
        {
            "name": "B5_Z5_cyclic_neg_order10_t3_c5",
            "was_open_in_v15": True,
            "v15_baseline_ub": 974,
            "generators": [
                {"kind": "neg"},
                {"kind": "perm", "perm": [1, 2, 3, 4, 0]},
            ],
            "certified_t3_bound": certified_t3_bound,
            "time_limit_s": 38.0,
            "seed": 2026121882,
            "c5_max_m": 1650,
            "c5_cap": 7000,
        },
        {
            "name": "B5_D4_pure_on0123_no_neg_order8",
            "was_open_in_v15": False,
            "v15_baseline_ub": None,
            "generators": [
                {"kind": "perm", "perm": [1, 2, 3, 0, 4]},
                {"kind": "perm", "perm": [3, 2, 1, 0, 4]},
            ],
            "certified_t3_bound": certified_t3_bound,
            "time_limit_s": 38.0,
            "seed": 2026121883,
            "c5_max_m": 1650,
            "c5_cap": 6000,
        },
        {
            "name": "B5_S3_x_S2_pure_no_neg_order12",
            "was_open_in_v15": False,
            "v15_baseline_ub": None,
            "generators": [
                {"kind": "perm", "perm": [1, 2, 0, 3, 4]},
                {"kind": "perm", "perm": [1, 0, 2, 3, 4]},
                {"kind": "perm", "perm": [0, 1, 2, 4, 3]},
            ],
            "certified_t3_bound": certified_t3_bound,
            "time_limit_s": 38.0,
            "seed": 2026121884,
            "c5_max_m": 1650,
            "c5_cap": 6000,
        },
        {
            "name": "B5_F20_pure_affine_no_neg_order20_t3",
            "was_open_in_v15": False,
            "v15_baseline_ub": None,
            "generators": [
                {"kind": "perm", "perm": [1, 2, 3, 4, 0]},
                {"kind": "perm", "perm": [0, 2, 4, 1, 3]},
            ],
            "certified_t3_bound": certified_t3_bound,
            "time_limit_s": 38.0,
            "seed": 2026121885,
            "c5_max_m": 1650,
            "c5_cap": 6000,
        },
        {
            "name": "Z7_paley12056_x_Z2_revneg_order14",
            "was_open_in_v15": False,
            "v15_baseline_ub": None,
            "generators": [
                {"kind": "shift", "vec": [1, 2, 0, 5, 6]},
                {"kind": "signed_perm", "perm": [4, 3, 2, 1, 0], "axes": [0, 1, 2, 3, 4]},
            ],
            "certified_t3_bound": certified_t3_bound,
            "time_limit_s": 38.0,
            "seed": 2026121886,
            "c5_max_m": 1650,
            "c5_cap": 6000,
        },
        {
            "name": "Z7_antidiag13046_x_D2_revneg_order28",
            "was_open_in_v15": False,
            "v15_baseline_ub": None,
            "generators": [
                {"kind": "shift", "vec": [1, 3, 0, 4, 6]},
                {"kind": "signed_perm", "perm": [4, 3, 2, 1, 0], "axes": [0, 1, 2, 3, 4]},
                {"kind": "neg"},
            ],
            "certified_t3_bound": certified_t3_bound,
            "time_limit_s": 38.0,
            "seed": 2026121887,
            "c5_max_m": 1650,
            "c5_cap": 6000,
        },
    ]


def build_v16_partition_descriptors() -> List[WorkloadDescriptor]:
    return [
        WorkloadDescriptor(
            workload_id="W0_C7_1_2_3_EXACT_BASE_CAPACITIES",
            problem_id="SHANNON_C7_5",
            workload_kind="sat_cdcl_cube_and_conquer",
            requires_gpu=False,
            estimated_shard_wall_sec=35,
            estimated_ram_gib=2,
            seed_sha256=SEED_367_CANONICAL_SHA256,
            subspace_selector="C7_1_eq_3_C7_2_eq_10_C7_3_eq_33_exact",
        ),
        WorkloadDescriptor(
            workload_id="W1A_SHANNON_QUOTIENT_T3_33_8SUBGROUPS",
            problem_id="SHANNON_C7_5",
            workload_kind="cpsat_bounded_quotient_and_tube_cuts",
            requires_gpu=False,
            estimated_shard_wall_sec=45,
            estimated_ram_gib=2,
            seed_sha256=SEED_367_CANONICAL_SHA256,
            subspace_selector="v16_8subgroups_with_490_T3_le_33_and_fast_bitmask_C5",
        ),
        WorkloadDescriptor(
            workload_id="W1B_QUINTIC_R03_21CROSSBASIN_24SEXTIC_6BASIN_3TO4",
            problem_id="SHANNON_C7_5",
            workload_kind="cpsat_polynomial_and_cross_basin_cavities",
            requires_gpu=False,
            estimated_shard_wall_sec=35,
            estimated_ram_gib=2,
            seed_sha256=SEED_367_CANONICAL_SHA256,
            subspace_selector="v16_quintic_R03_gap_21_v40_crossbasin_24_sextic_H0_H5_3to4",
        ),
        WorkloadDescriptor(
            workload_id="W2A_RAMSEY_UNRES17_ALL769_3V_DEG10_AND_DEG9_REPAIR",
            problem_id="RAMSEY_R3_10_40",
            workload_kind="exact_k_vertex_bitset_bnb_frontier",
            requires_gpu=False,
            estimated_shard_wall_sec=30,
            estimated_ram_gib=2,
            seed_sha256=UNRES_SEED_CANONICAL_SHA256,
            subspace_selector="unres17_all_769_zero_rem_3v_7top_deg10_lt17_and_deg9_lt20",
        ),
        WorkloadDescriptor(
            workload_id="W2B_RAMSEY_UNRES17_ALL751_V0_QUADS_AND_DEG9_RANKS_128_383",
            problem_id="RAMSEY_R3_10_40",
            workload_kind="exact_k_vertex_bitset_bnb_frontier",
            requires_gpu=False,
            estimated_shard_wall_sec=45,
            estimated_ram_gib=2,
            seed_sha256=DEG9_SEED_CANONICAL_SHA256,
            subspace_selector="unres17_all751_0inQ_deg9_plus_v25_ranks_128_to_383_s4_41top",
        ),
        WorkloadDescriptor(
            workload_id="W2C_RAMSEY_BOUNDED_GUIDED_TABU_CPSAT_4V_POLISH",
            problem_id="RAMSEY_R3_10_40",
            workload_kind="bounded_hybrid_tabu_cpsat_polish",
            requires_gpu=False,
            estimated_shard_wall_sec=30,
            estimated_ram_gib=2,
            seed_sha256=UNRES_SEED_CANONICAL_SHA256,
            subspace_selector="v16_4shards_20s_guided_tabu_plus_cpsat_4v_polish",
        ),
    ]


def run_v16_campaign(dry_run: bool = False) -> Dict[str, Any]:
    t_wall0 = time.perf_counter()
    ru0 = resource.getrusage(resource.RUSAGE_SELF)
    now_utc = datetime.now(timezone.utc)
    started_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    today_str = now_utc.strftime("%Y-%m-%d")

    contract = load_partition_contract_json()
    partition_audit = verify_batch_non_collision(build_v16_partition_descriptors())
    if not partition_audit["disjoint_and_duplicate_free"] or partition_audit["colab_count"] != 0:
        raise RuntimeError(f"Modal/Colab partition check failed: {partition_audit}")

    preflight = check_modal_token_preflight()
    basins = load_v40_7_nonisomorphic_367_basins()

    if dry_run:
        guard = LiveModalBillingHardStopGuard(require_live_sync_for_modal=False, live_billing_ok=True)
        est_nano = guard.estimate_shard_nano_usd(cpu_cores=4.0, ram_gib=2.0, wall_sec=35.0) * 37
        return {
            "package_code": PACKAGE_CODE,
            "version": VERSION_TAG,
            "account": ACCOUNT_ID,
            "model": ACTIVE_MODEL,
            "status": "DRY_RUN_READY",
            "preflight": preflight,
            "partition_audit": partition_audit,
            "loaded_367_basins": len(basins),
            "estimated_compute_usd": round(est_nano / float(NANO_USD_PER_USD), 6),
            "budget_guard": guard.report(),
        }

    billing_before = query_single_call_modal_billing(today_str)
    guard = LiveModalBillingHardStopGuard(
        live_monthly_nano_usd=int(billing_before.get("month_nano", 0)),
        live_daily_nano_usd=int(billing_before.get("day_nano", 0)),
        safe_cap_usd=28.5,
        daily_alarm_usd=0.90,
        require_live_sync_for_modal=True,
        live_billing_ok=bool(billing_before.get("ok")),
    )
    est_nano = guard.estimate_shard_nano_usd(cpu_cores=4.0, ram_gib=2.0, wall_sec=35.0) * 37
    hard_dec = guard.evaluate_hard_stop(est_nano)
    if not hard_dec.admitted:
        raise RuntimeError(f"LiveModalBillingHardStopGuard blocked v16 launch: {hard_dec.reason}")
    guard.reserve("STRAT-A38959893C-v16-37containers", est_nano)

    if not preflight.get("ready") or modal is None:
        guard.rollback("STRAT-A38959893C-v16-37containers", est_nano, reason="MODAL_NOT_READY")
        raise RuntimeError("Modal credentials or SDK unavailable; refusing heavy alp-bulut fallback")

    all_pairs = []
    for i in range(len(basins)):
        for j in range(i + 1, len(basins)):
            all_pairs.append(
                {
                    "a_label": basins[i]["label"],
                    "b_label": basins[j]["label"],
                    "a_ids": basins[i]["encoded_ids"],
                    "b_ids": basins[j]["encoded_ids"],
                    "lee_l1_radius": 3,
                }
            )
    harvested_only = basins[1:]
    w1b_specs: List[Dict[str, Any]] = [
        {"kind": "quintic_gap_and_3to4_basins", "basins": harvested_only[:3]},
        {"kind": "3to4_basins_only", "basins": harvested_only[3:]},
        {"kind": "cross_basin_pairs", "pairs": all_pairs[0:3]},
        {"kind": "cross_basin_pairs", "pairs": all_pairs[3:6]},
        {"kind": "cross_basin_pairs", "pairs": all_pairs[6:9]},
        {"kind": "cross_basin_pairs", "pairs": all_pairs[9:12]},
        {"kind": "cross_basin_pairs", "pairs": all_pairs[12:15]},
        {"kind": "cross_basin_pairs", "pairs": all_pairs[15:18]},
        {"kind": "cross_basin_pairs", "pairs": all_pairs[18:21]},
        {"kind": "sextic_forms", "form_names": ["sextic_fermat_hamming_weight"]},
        {"kind": "sextic_forms", "form_names": ["sextic_weighted_fermat_12345"]},
        {"kind": "sextic_forms", "form_names": ["sextic_diff_6th"]},
        {"kind": "sextic_forms", "form_names": ["sextic_cyc_4_2"]},
        {"kind": "sextic_forms", "form_names": ["sextic_cyc_2_2_2"]},
        {"kind": "sextic_forms", "form_names": ["sextic_trace_cube_pair"]},
    ]
    w2c_specs = [
        {"label": "tabu_cpsat_deg9_from_v25_s1", "seed": 2026121891, "max_deg_cap": 9, "adj_masks": list(DEG9_SEED)},
        {"label": "tabu_cpsat_deg9_from_unres17_repair_s2", "seed": 2026121892, "max_deg_cap": 9, "adj_masks": list(UNRES_SEED)},
        {"label": "tabu_cpsat_deg10_from_unres17_s3", "seed": 2026121893, "max_deg_cap": 10, "adj_masks": list(UNRES_SEED)},
        {"label": "tabu_cpsat_deg10_from_unres17_s4", "seed": 2026121894, "max_deg_cap": 10, "adj_masks": list(UNRES_SEED)},
    ]

    with app.run():
        modal_run_id = str(app.app_id)
        h_0 = modal_worker_0_base_capacities.spawn()
        h_1b = [modal_worker_1b_shannon_cavities.spawn(s) for s in w1b_specs]
        h_2c = [modal_worker_2c_ramsey_tabu_cpsat.spawn(s) for s in w2c_specs]

        res_0_raw = h_0.get()
        if not res_0_raw.get("all_base_capacities_valid"):
            guard.rollback("STRAT-A38959893C-v16-37containers", est_nano, reason="W0_BASE_CAPACITY_FAIL")
            raise RuntimeError(f"Fail-closed: Workload 0 base capacity check failed: {res_0_raw}")

        r_prep = res_0_raw.pop("ramsey_prep")
        unres_ver = r_prep["unres_ver"]
        deg9_ver = r_prep["deg9_ver"]
        unres_hitting = r_prep["unres_hitting"]
        unres_z3 = r_prep["unres_z3"]
        unres_z4_v0 = r_prep["unres_z4_v0"]
        deg9_z4_total = int(r_prep["deg9_z4_total_count"])
        deg9_z4_slice = r_prep["deg9_z4_slice_128_383"]
        res_0 = res_0_raw

        t3_bound = int(res_0["certified_t3_upper_bound"])
        w1a_specs = build_w1a_subgroup_specs(t3_bound)
        w2a_specs = [
            {
                "shard_id": 0,
                "adj_masks": list(UNRES_SEED),
                "triples": [t for idx, t in enumerate(unres_z3) if idx % 2 == 0],
                "max_deg_cap": 10,
                "threshold": 17,
                "compute_exact_v0_min": False,
            },
            {
                "shard_id": 1,
                "adj_masks": list(UNRES_SEED),
                "triples": [t for idx, t in enumerate(unres_z3) if idx % 2 == 1],
                "max_deg_cap": 10,
                "threshold": 17,
                "compute_exact_v0_min": False,
            },
            {
                "shard_id": 2,
                "adj_masks": list(UNRES_SEED),
                "triples": [t for idx, t in enumerate(unres_z3) if idx % 2 == 0],
                "max_deg_cap": 9,
                "threshold": 20,
                "compute_exact_v0_min": True,
            },
            {
                "shard_id": 3,
                "adj_masks": list(UNRES_SEED),
                "triples": [t for idx, t in enumerate(unres_z3) if idx % 2 == 1],
                "max_deg_cap": 9,
                "threshold": 20,
                "compute_exact_v0_min": True,
            },
        ]
        w2b_specs: List[Dict[str, Any]] = []
        for sid in range(6):
            w2b_specs.append(
                {
                    "shard_id": sid,
                    "family": "unres17_all751_v0_quads_deg9_repair",
                    "adj_masks": list(UNRES_SEED),
                    "quads": [q for idx, q in enumerate(unres_z4_v0) if idx % 6 == sid],
                    "threshold": 20,
                    "max_deg_cap": 9,
                }
            )
        for sid in range(6):
            w2b_specs.append(
                {
                    "shard_id": 6 + sid,
                    "family": "v25_deg9_disjoint_ranks_128_383",
                    "adj_masks": list(DEG9_SEED),
                    "quads": [q for idx, q in enumerate(deg9_z4_slice) if idx % 6 == sid],
                    "threshold": 20,
                    "max_deg_cap": 9,
                }
            )

        h_1a = [modal_worker_1a_shannon_quotient.spawn(s) for s in w1a_specs]
        h_2a = [modal_worker_2a_ramsey_unres17_3v.spawn(s) for s in w2a_specs]
        h_2b = [modal_worker_2b_ramsey_4v_s4.spawn(s) for s in w2b_specs]

        res_1a = [h.get() for h in h_1a]
        res_1b = [h.get() for h in h_1b]
        res_2a = [h.get() for h in h_2a]
        res_2b = [h.get() for h in h_2b]
        res_2c = [h.get() for h in h_2c]

    wall_s = round(time.perf_counter() - t_wall0, 4)
    ru1 = resource.getrusage(resource.RUSAGE_SELF)
    client_cpu_s = round((ru1.ru_utime - ru0.ru_utime) + (ru1.ru_stime - ru0.ru_stime), 4)
    client_cpu_pct = round(100.0 * client_cpu_s / max(wall_s, 0.001), 2)

    total_container_s = (
        float(res_0["elapsed_s"])
        + sum(float(r["elapsed_s"]) for r in res_1a)
        + sum(float(r["elapsed_s"]) for r in res_1b)
        + sum(float(r["elapsed_s"]) for r in res_2a)
        + sum(float(r["elapsed_s"]) for r in res_2b)
        + sum(float(r["elapsed_s"]) for r in res_2c)
    )
    actual_nano = guard.estimate_shard_nano_usd(cpu_cores=4.0, ram_gib=2.0, wall_sec=total_container_s)
    guard.commit("STRAT-A38959893C-v16-37containers", est_nano, actual_nano)
    billing_after = query_single_call_modal_billing(today_str)

    q_gap_closure = next(grp["quintic_gap_closure"] for grp in res_1b if "quintic_gap_closure" in grp)
    basin_3to4_audits = [b for grp in res_1b for b in grp.get("basin_3to4_audits", [])]
    cross_basin_slices = [s for grp in res_1b if grp.get("kind") == "cross_basin_pairs" for s in grp["slices"]]
    sextic_slices = [s for grp in res_1b if grp.get("kind") == "sextic_forms" for s in grp["slices"]]

    res_2a_deg10 = [r for r in res_2a if r["max_deg_cap"] == 10]
    res_2a_deg9 = [r for r in res_2a if r["max_deg_cap"] == 9]
    v0_repairs_all = sorted(
        [x for r in res_2a_deg9 for x in r["v0_exact_deg9_repairs"]],
        key=lambda x: (int(x["exact_min_deg9_I10"]), x["triple"]),
    )
    res_2b_unres_v0 = [r for r in res_2b if r["family"] == "unres17_all751_v0_quads_deg9_repair"]
    res_2b_v25_slice = [r for r in res_2b if r["family"] == "v25_deg9_disjoint_ranks_128_383"]

    found_368_any = (
        any(int(r["best_lifted"]) >= 368 for r in res_1a)
        or (q_gap_closure.get("found_368_witness") is not None)
        or any(s.get("found_368_witness") is not None for s in cross_basin_slices + sextic_slices)
    )
    found_r310_zero_any = (
        any(int(w["verification"]["exact_I10"]) == 0 for r in res_2a for w in r["improved_witnesses"])
        or any(int(w["verification"]["exact_I10"]) == 0 for r in res_2b for w in r["improved_witnesses"])
        or any(int(r["best_verification"]["exact_I10"]) == 0 for r in res_2c)
    )

    payload: Dict[str, Any] = {
        "package_code": PACKAGE_CODE,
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
            "total_remote_containers": 37,
            "vcpus_per_container": 4,
            "client_wall_s": wall_s,
            "client_cpu_s": client_cpu_s,
            "client_cpu_percent": client_cpu_pct,
            "total_remote_container_s": round(total_container_s, 3),
            "total_remote_vcpu_s": round(4.0 * total_container_s, 3),
        },
        "workload_0_exact_c7_base_capacities": res_0,
        "workload_1a_shannon_quotient_t3_subgroups": {
            "certified_t3_bound_applied": t3_bound,
            "classes_tested": len(res_1a),
            "v15_open_classes_reattacked": sum(1 for r in res_1a if r["was_open_in_v15"]),
            "v15_open_classes_now_proved_lt_368": sum(
                1 for r in res_1a if r["was_open_in_v15"] and r["proved_lt_368"]
            ),
            "total_proved_lt_368_count": sum(1 for r in res_1a if r["proved_lt_368"]),
            "optimal_count": sum(1 for r in res_1a if r["status"] == "OPTIMAL"),
            "results": res_1a,
        },
        "workload_1b_shannon_cavities_and_v40_basins": {
            "v15_quintic_diff_5th_R03_gap_closure": q_gap_closure,
            "v40_harvested_basins_3to4_audited_count": len(basin_3to4_audits),
            "v40_harvested_basins_all_8171255_triples_local_opt": all(
                bool(b["all_8171255_triples_3to4_local_optimum_certified"]) for b in basin_3to4_audits
            ),
            "basin_3to4_audits": basin_3to4_audits,
            "cross_basin_21_pairs_tested": len(cross_basin_slices),
            "cross_basin_21_pairs_triple_unsat": sum(1 for s in cross_basin_slices if s["triple_solver_unsat"]),
            "cross_basin_slices": cross_basin_slices,
            "sextic_24_slices_tested": len(sextic_slices),
            "sextic_24_slices_triple_unsat": sum(1 for s in sextic_slices if s["triple_solver_unsat"]),
            "sextic_slices": sextic_slices,
        },
        "workload_2a_ramsey_unres17_3vertex_closure": {
            "unres17_seed_verification": unres_ver,
            "unres17_hitting_sequence": unres_hitting,
            "deg10_lt17_triples_checked": sum(int(r["triples_checked"]) for r in res_2a_deg10),
            "deg10_lt17_improved_count": sum(int(r["improved_count"]) for r in res_2a_deg10),
            "deg9_repair_lt20_triples_checked": sum(int(r["triples_checked"]) for r in res_2a_deg9),
            "deg9_repair_overcap_outside_T_pruned": sum(int(r["overcap_outside_T_pruned"]) for r in res_2a_deg9),
            "deg9_repair_lt20_improved_count": sum(int(r["improved_count"]) for r in res_2a_deg9),
            "v0_triples_exact_deg9_repair_count": len(v0_repairs_all),
            "min_achievable_deg9_I10_across_v0_triples": (
                min(int(x["exact_min_deg9_I10"]) for x in v0_repairs_all) if v0_repairs_all else None
            ),
            "v0_exact_deg9_repairs": v0_repairs_all,
            "shards": res_2a,
        },
        "workload_2b_ramsey_4vertex_s4_frontiers": {
            "deg9_seed_verification": deg9_ver,
            "unres17_all751_v0_quads_deg9_repair": {
                "quads_checked": sum(int(r["quads_checked"]) for r in res_2b_unres_v0),
                "topology_subproblems": sum(int(r["total_quad_topology_subproblems"]) for r in res_2b_unres_v0),
                "improved_lt20_count": sum(int(r["improved_count"]) for r in res_2b_unres_v0),
                "improved_witnesses": [w for r in res_2b_unres_v0 for w in r["improved_witnesses"]],
                "shards": res_2b_unres_v0,
            },
            "v25_deg9_disjoint_ranks_128_383": {
                "rank_window": [128, 383],
                "total_zero_rem_quads_in_v25": deg9_z4_total,
                "quads_checked": sum(int(r["quads_checked"]) for r in res_2b_v25_slice),
                "topology_subproblems": sum(int(r["total_quad_topology_subproblems"]) for r in res_2b_v25_slice),
                "improved_lt20_count": sum(int(r["improved_count"]) for r in res_2b_v25_slice),
                "improved_witnesses": [w for r in res_2b_v25_slice for w in r["improved_witnesses"]],
                "shards": res_2b_v25_slice,
            },
        },
        "workload_2c_ramsey_guided_tabu_cpsat_polish": {
            "shards_tested": len(res_2c),
            "best_deg9_I10": min(int(r["best_verification"]["exact_I10"]) for r in res_2c if r["max_deg_cap"] == 9),
            "best_deg10_I10": min(int(r["best_verification"]["exact_I10"]) for r in res_2c if r["max_deg_cap"] == 10),
            "results": res_2c,
        },
        "global_open_targets_reached": {
            "shannon_c7_5_ge_368": found_368_any,
            "ramsey_r3_10_40_i10_eq_0": found_r310_zero_any,
        },
    }

    encoded = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if chr(36).encode("utf-8") in encoded:
        raise RuntimeError("KURAL-3 violation: forbidden ASCII 36 found in Modal v16 output")
    sha = hashlib.sha256(encoded).hexdigest()

    write_targets = [
        MODAL_DIR / "outputs" / "strat_a38959893c_fsporkulubu9_modal_v16_live_run.json",
        ERDOS_WS_DIR / "data" / "verified_witnesses" / "strat_a38959893c_fsporkulubu9_modal_v16.json",
    ]
    if ERDOS_GIT_DIR.is_dir():
        write_targets.append(
            ERDOS_GIT_DIR / "data" / "verified_witnesses" / "strat_a38959893c_fsporkulubu9_modal_v16.json"
        )
    for out_p in write_targets:
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_bytes(encoded)
        pathlib.Path(str(out_p) + ".sha256").write_text(f"{sha}  {out_p.name}\n", encoding="utf-8")

    unver_payload: Dict[str, Any] = {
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
                "certified_alpha_c7_3": res_0["certified_t3_upper_bound"],
                "remaining_open_quotient_subgroups_in_v16": [
                    r["name"] for r in res_1a if not r["proved_lt_368"]
                ],
            },
            "Ramsey_R3_10_40_I10_eq_0": {
                "status": "REACHED" if found_r310_zero_any else "UNVERIFIED_ACIK",
                "best_verified_unrestricted_I10": 17,
                "best_verified_deg9_I10": min(
                    [
                        20,
                        *(int(w["verification"]["exact_I10"]) for r in res_2a_deg9 for w in r["improved_witnesses"]),
                        *(int(w["verification"]["exact_I10"]) for r in res_2b_unres_v0 for w in r["improved_witnesses"]),
                        *(int(w["verification"]["exact_I10"]) for r in res_2b_v25_slice for w in r["improved_witnesses"]),
                    ]
                ),
            },
        },
    }
    unver_bytes = (json.dumps(unver_payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if chr(36).encode("utf-8") in unver_bytes:
        raise RuntimeError("KURAL-3 violation in unverified record")
    unver_sha = hashlib.sha256(unver_bytes).hexdigest()

    unver_targets = [
        ERDOS_WS_DIR / "unverified" / PACKAGE_CODE / "strat_a38959893c_unverified_targets.json",
    ]
    if ERDOS_GIT_DIR.is_dir():
        unver_targets.append(
            ERDOS_GIT_DIR / "unverified" / PACKAGE_CODE / "strat_a38959893c_unverified_targets.json"
        )
    for up in unver_targets:
        up.parent.mkdir(parents=True, exist_ok=True)
        up.write_bytes(unver_bytes)
        pathlib.Path(str(up) + ".sha256").write_text(f"{unver_sha}  {up.name}\n", encoding="utf-8")

    payload["output_sha256"] = sha
    payload["unverified_sha256"] = unver_sha
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="STRAT-A38959893C Modal v16 Parallel Shannon & Ramsey Runner")
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()

    if not args.run_live and not args.dry_run:
        print(json.dumps({"package_code": PACKAGE_CODE, "version": VERSION_TAG, "ready": True}, indent=2))
        return

    rep = run_v16_campaign(dry_run=args.dry_run)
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
        "w0_c3_exact_33_certified": rep["workload_0_exact_c7_base_capacities"]["c3_exact_33_certified"],
        "w0_certified_t3_bound": rep["workload_0_exact_c7_base_capacities"]["certified_t3_upper_bound"],
        "w1a_proved_lt_368": rep["workload_1a_shannon_quotient_t3_subgroups"]["total_proved_lt_368_count"],
        "w1a_v15_open_closed": rep["workload_1a_shannon_quotient_t3_subgroups"]["v15_open_classes_now_proved_lt_368"],
        "w1a_summary": [
            {
                "name": r["name"],
                "valid_orbits": r["valid_orbits"],
                "t3_cuts": r["tube_t3_cuts"],
                "c5_cuts": r["c5_odd_hole_cuts"],
                "status": r["status"],
                "best_lifted": r["best_lifted"],
                "upper_bound": r["upper_bound"],
                "proved_lt_368": r["proved_lt_368"],
            }
            for r in rep["workload_1a_shannon_quotient_t3_subgroups"]["results"]
        ],
        "w1b_quintic_R03_triple_unsat": rep["workload_1b_shannon_cavities_and_v40_basins"][
            "v15_quintic_diff_5th_R03_gap_closure"
        ]["triple_solver_unsat"],
        "w1b_v40_6basins_3to4_opt": rep["workload_1b_shannon_cavities_and_v40_basins"][
            "v40_harvested_basins_all_8171255_triples_local_opt"
        ],
        "w1b_cross_basin_triple_unsat": rep["workload_1b_shannon_cavities_and_v40_basins"][
            "cross_basin_21_pairs_triple_unsat"
        ],
        "w1b_sextic_triple_unsat": rep["workload_1b_shannon_cavities_and_v40_basins"][
            "sextic_24_slices_triple_unsat"
        ],
        "w2a_unres17_deg10_lt17_improved": rep["workload_2a_ramsey_unres17_3vertex_closure"][
            "deg10_lt17_improved_count"
        ],
        "w2a_unres17_deg9_lt20_improved": rep["workload_2a_ramsey_unres17_3vertex_closure"][
            "deg9_repair_lt20_improved_count"
        ],
        "w2a_min_v0_3v_deg9_repair_I10": rep["workload_2a_ramsey_unres17_3vertex_closure"][
            "min_achievable_deg9_I10_across_v0_triples"
        ],
        "w2b_unres17_751_v0_quads_lt20_improved": rep["workload_2b_ramsey_4vertex_s4_frontiers"][
            "unres17_all751_v0_quads_deg9_repair"
        ]["improved_lt20_count"],
        "w2b_v25_256_quads_128_383_lt20_improved": rep["workload_2b_ramsey_4vertex_s4_frontiers"][
            "v25_deg9_disjoint_ranks_128_383"
        ]["improved_lt20_count"],
        "w2c_best_deg9_I10": rep["workload_2c_ramsey_guided_tabu_cpsat_polish"]["best_deg9_I10"],
        "w2c_best_deg10_I10": rep["workload_2c_ramsey_guided_tabu_cpsat_polish"]["best_deg10_I10"],
        "output_sha256": rep["output_sha256"],
        "unverified_sha256": rep["unverified_sha256"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
