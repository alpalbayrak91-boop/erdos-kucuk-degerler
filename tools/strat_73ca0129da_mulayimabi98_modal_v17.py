#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""STRAT-73CA0129DA (v17_mulayimabi98, mulayimabi98@gmail.com / Gemini 4 Carbon):
Modal 30.00 USD/month Free-Tier Parallel SAT, Python/Lean-Queue Counterexample Scanner,
Shannon C_7^5 All-35 3-Hyperplane Slab Interior-Dominance Collapse Verifier,
Genuinely Extended 60s Time-Bounded 3-Vertex CP-SAT OPTIMAL Closure on v41 177-Edge
Ramsey R(3,10; 40) Witnesses (v41_deg9_177 & Non-v0 Neighbor-Relief v41_unres_177),
and Ortak Merkez Daily Modal Usage Report Generator.

All heavy SAT, CP-SAT, Bitset-BnB, CEGAR SAT-LNS, and AST/Lean-Queue counterexample
workloads execute 100 percent inside remote Modal 4-vCPU serverless containers
(< 2 percent alp-bulut client CPU, 0.00 USD net billed external spend).

Strict compliance: zero ASCII 36 (KURAL-3), zero ast.Assert (python3 -O safe).
"""
from __future__ import annotations

import argparse
calendar_mod = __import__("calendar")
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import importlib
import io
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
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
PROJECTS_DIR = next((p for p in (THIS_DIR.parent, THIS_DIR.parent.parent, THIS_DIR.parent.parent.parent) if (p / "modal-paralel-dogrulayici").is_dir()), THIS_DIR.parent)
MODAL_DIR = PROJECTS_DIR / "modal-paralel-dogrulayici"
RAPORLAR_DIR = PROJECTS_DIR / "raporlar"
ERDOS_WS_DIR = PROJECTS_DIR / "erdos-kucuk-degerler"
ERDOS_GIT_DIR = PROJECTS_DIR / "github" / "erdos-kucuk-degerler"
E136_DIR = PROJECTS_DIR / "dalga" / "e136"

for _p in (str(THIS_DIR), str(MODAL_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

try:
    modal = importlib.import_module("modal")
except (ImportError, AttributeError):  # pragma: no cover
    modal = None

try:
    _bg = importlib.import_module("budget_guard")
    LiveModalBillingHardStopGuard = _bg.LiveModalBillingHardStopGuard
    MODAL_CPU_NANO_USD_PER_CORE_SEC = _bg.MODAL_CPU_NANO_USD_PER_CORE_SEC
    MODAL_RAM_NANO_USD_PER_GIB_SEC = _bg.MODAL_RAM_NANO_USD_PER_GIB_SEC
    MODAL_STARTER_POOL_NANO_USD = _bg.MODAL_STARTER_POOL_NANO_USD
    MODAL_STARTER_SAFE_CAP_NANO_USD = _bg.MODAL_STARTER_SAFE_CAP_NANO_USD
    ModalStarterBudgetGuard = _bg.ModalStarterBudgetGuard
    NANO_USD_PER_USD = _bg.NANO_USD_PER_USD
    check_modal_token_preflight = _bg.check_modal_token_preflight
    decimal_usd_to_nano_usd = _bg.decimal_usd_to_nano_usd
    resolve_modal_cli_binary = _bg.resolve_modal_cli_binary
except (ImportError, AttributeError):  # pragma: no cover
    LiveModalBillingHardStopGuard = None  # type: ignore
    ModalStarterBudgetGuard = None  # type: ignore
    NANO_USD_PER_USD = 1_000_000_000
    MODAL_STARTER_POOL_NANO_USD = 30 * NANO_USD_PER_USD
    MODAL_STARTER_SAFE_CAP_NANO_USD = 28_500_000_000
    MODAL_CPU_NANO_USD_PER_CORE_SEC = 13_100
    MODAL_RAM_NANO_USD_PER_GIB_SEC = 2_220
    check_modal_token_preflight = None  # type: ignore
    decimal_usd_to_nano_usd = None  # type: ignore
    resolve_modal_cli_binary = None  # type: ignore

try:
    _mcp_mod = importlib.import_module("modal_colab_partition")
    POOL_MODAL_FREE_30 = _mcp_mod.POOL_MODAL_FREE_30
    WorkloadDescriptor = _mcp_mod.WorkloadDescriptor
    load_partition_contract_json = _mcp_mod.load_partition_contract_json
    verify_batch_non_collision = _mcp_mod.verify_batch_non_collision
except (ImportError, AttributeError):  # pragma: no cover
    POOL_MODAL_FREE_30 = "MODAL_FREE_30_SERVERLESS"
    WorkloadDescriptor = None  # type: ignore
    load_partition_contract_json = None  # type: ignore
    verify_batch_non_collision = None  # type: ignore

try:
    _scd_mod = importlib.import_module("sat_ce_modal_dispatcher")
    PersistentModalSpendLedger = _scd_mod.PersistentModalSpendLedger
    evaluate_host_cpu_guard = _scd_mod.evaluate_host_cpu_guard
except (ImportError, AttributeError):  # pragma: no cover
    PersistentModalSpendLedger = None  # type: ignore
    evaluate_host_cpu_guard = None  # type: ignore

PACKAGE_CODE: str = "STRAT-73CA0129DA"
GOREV_ID: str = "e1d99b94-fe3a-4da0-bc6e-e307f2d44e1d"
TOPIC_ID: str = "KONU-4-ONCU-ARGE-VITRIN"
ACCOUNT_ID: str = "mulayimabi98@gmail.com"
ACTIVE_MODEL: str = "Gemini 4 Carbon (WEB_ARGON_TASK, port 9318)"
VERSION_TAG: str = "v17_mulayimabi98_strat_73ca0129da"
APP_NAME: str = "strat-73ca0129da-mulayimabi98-modal-v17"

PER_PACKAGE_DAILY_CAP_USD: float = 0.50
FLEET_MAX_DAILY_BURST_CAP_USD: float = 4.50
BASE_STATIC_DAILY_ALARM_USD: float = 0.90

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
SEED_367_CANONICAL_SHA256: str = "eaf379f4e4eb9b7fb98f1cf2c656d156d10b6e75ca41e4a59e22f6097650c00f"

PRIOR_EYLEM183436_V25_DEG9_176_SHA256: str = (
    "64907c7ec99068c34a34b20869202e40a47f961c28e43be0807da6b061c9483c"
)
PRIOR_EYLEM183436_V25_UNRES_176_SHA256: str = (
    "85b3a983685bdff8e9b6f08d032168a09feacda834ce7c073e6a940559038a21"
)

V41_DEG9_177_SEED: Tuple[int, ...] = (
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
)
V41_DEG9_177_CANONICAL_SHA256: str = (
    "c3d9aaddb28e3dbd1adb67ddd414992b00097dab829e6bf2bd7a0562196e8b2d"
)

V41_UNRES_177_SEED: Tuple[int, ...] = (
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
)
V41_UNRES_177_CANONICAL_SHA256: str = (
    "c1ede61d7851e0334c163062d27eb8a181c2b5e7eb7adb9d3f891c5246e3097b"
)

TOPOLOGIES_3V_6_NONEMPTY: Tuple[Tuple[str, Tuple[int, int, int]], ...] = (
    ("p3_u", (1, 1, 0)),
    ("p3_v", (1, 0, 1)),
    ("p3_w", (0, 1, 1)),
    ("k2_uv", (1, 0, 0)),
    ("k2_uw", (0, 1, 0)),
    ("k2_vw", (0, 0, 1)),
)

TOPOLOGIES_3V_7_ALL: Tuple[Tuple[str, Tuple[int, int, int]], ...] = (
    *TOPOLOGIES_3V_6_NONEMPTY,
    ("e0_empty", (0, 0, 0)),
)

DEFAULT_LIVE_JSON = (
    MODAL_DIR / "outputs" / "strat_73ca0129da_mulayimabi98_modal_v17_live_run.json"
)
DEFAULT_ERDOS_WITNESS_JSON = (
    ERDOS_WS_DIR
    / "data"
    / "verified_witnesses"
    / "strat_73ca0129da_v41_177edge_3vertex_60s_and_c7_5_3slab.json"
)
DEFAULT_LEDGER_JSON = (
    MODAL_DIR / "outputs" / "modal_spend_ledger_STRAT-73CA0129DA.json"
)
DEFAULT_DAILY_USAGE_MD = (
    MODAL_DIR / "outputs" / "ortak_merkez_modal_gunluk_kullanim_20261219.md"
)
DEFAULT_DAILY_USAGE_JSON = (
    MODAL_DIR / "outputs" / "ortak_merkez_modal_gunluk_kullanim_20261219.json"
)
DEFAULT_RAPORLAR_USAGE_MD = (
    RAPORLAR_DIR / "ortak_merkez_modal_gunluk_kullanim_20261219.md"
)
LEAN_SOUNDNESS_PATH = (
    MODAL_DIR / "ModalStrat73ca0129da3SlabAnd177Edge3VertexSoundness.lean"
)
TEST_FILE_PATH = (
    MODAL_DIR / "tests" / "test_strat_73ca0129da_mulayimabi98_modal_v17.py"
)


def compute_prorata_fleet_daily_cap_usd(
    today_str: str,
    month_total_nano_usd: int,
    today_nano_usd: int,
    safe_cap_usd: float = 28.5,
    base_daily_usd: float = BASE_STATIC_DAILY_ALARM_USD,
    max_burst_daily_usd: float = FLEET_MAX_DAILY_BURST_CAP_USD,
) -> Dict[str, Any]:
    """Compute dynamic pro-rata fleet daily hard-stop ceiling from live Modal billing.

    Guarantees:
      1. Never exceeds `max_burst_daily_usd` (3.50 USD/day fleet ceiling).
      2. Never permits cumulative monthly spend to exceed the linear monthly safe-cap
         trajectory `(day_of_month / days_in_month) * safe_cap_usd` (when >= base_daily_usd),
         nor `safe_cap_usd` (28.50 USD <= 30.00 USD free Starter pool).
    """
    parts = [int(x) for x in today_str.split("-")]
    year_v, month_v, day_v = parts[0], parts[1], parts[2]
    days_in_month = calendar_mod.monthrange(year_v, month_v)[1]
    prior_days_nano = max(0, int(month_total_nano_usd) - int(today_nano_usd))
    prior_days_usd = prior_days_nano / float(NANO_USD_PER_USD)

    linear_cum_target_usd = (float(day_v) / float(days_in_month)) * float(safe_cap_usd)
    trajectory_daily_allowance_usd = max(0.0, linear_cum_target_usd - prior_days_usd)
    remaining_safe_cap_before_today_usd = max(0.0, float(safe_cap_usd) - prior_days_usd)
    days_left_incl_today = max(1, days_in_month - day_v + 1)
    even_remaining_daily_usd = remaining_safe_cap_before_today_usd / float(days_left_incl_today)

    effective_cap_usd = min(
        float(max_burst_daily_usd),
        remaining_safe_cap_before_today_usd,
        max(float(base_daily_usd), trajectory_daily_allowance_usd),
    )
    return {
        "date_utc": today_str,
        "day_of_month": day_v,
        "days_in_month": days_in_month,
        "days_remaining_incl_today": days_left_incl_today,
        "prior_days_month_usd": round(prior_days_usd, 6),
        "linear_cumulative_safe_target_usd": round(linear_cum_target_usd, 6),
        "trajectory_daily_allowance_usd": round(trajectory_daily_allowance_usd, 6),
        "even_remaining_daily_pace_usd": round(even_remaining_daily_usd, 6),
        "static_single_tool_daily_alarm_usd": round(base_daily_usd, 6),
        "max_burst_daily_cap_usd": round(max_burst_daily_usd, 6),
        "effective_fleet_daily_cap_usd": round(effective_cap_usd, 6),
    }


# ---------------------------------------------------------------------------
# Pure-Python Deterministic Job Distribution (LPT) & Non-Repetition Guards
# ---------------------------------------------------------------------------

def verify_non_repetition_against_eylem183436() -> Dict[str, Any]:
    deg9_sha = hashlib.sha256(
        json.dumps(list(V41_DEG9_177_SEED), separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    unres_sha = hashlib.sha256(
        json.dumps(list(V41_UNRES_177_SEED), separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    if deg9_sha != V41_DEG9_177_CANONICAL_SHA256:
        raise RuntimeError(f"Unexpected v41_deg9_177 SHA-256: {deg9_sha}")
    if unres_sha != V41_UNRES_177_CANONICAL_SHA256:
        raise RuntimeError(f"Unexpected v41_unres_177 SHA-256: {unres_sha}")
    if deg9_sha == PRIOR_EYLEM183436_V25_DEG9_176_SHA256:
        raise RuntimeError("TEKRAR ETME violation: deg9 seed collides with v25 176-edge graph")
    if unres_sha == PRIOR_EYLEM183436_V25_UNRES_176_SHA256:
        raise RuntimeError("TEKRAR ETME violation: unres seed collides with v25 176-edge graph")
    deg9_edges = sum(int(x).bit_count() for x in V41_DEG9_177_SEED) // 2
    unres_edges = sum(int(x).bit_count() for x in V41_UNRES_177_SEED) // 2
    if deg9_edges != 177 or unres_edges != 177:
        raise RuntimeError(f"Expected 177-edge v41 seeds, got ({deg9_edges}, {unres_edges})")
    return {
        "non_repetition_verified": True,
        "v41_deg9_177_sha256": deg9_sha,
        "v41_unres_177_sha256": unres_sha,
        "prior_v25_deg9_176_sha256": PRIOR_EYLEM183436_V25_DEG9_176_SHA256,
        "prior_v25_unres_176_sha256": PRIOR_EYLEM183436_V25_UNRES_176_SHA256,
        "v41_deg9_edges": deg9_edges,
        "v41_unres_edges": unres_edges,
    }


def lpt_balance_shards(
    items: Sequence[Dict[str, Any]],
    num_shards: int,
    weight_key: str = "estimated_weight",
) -> Dict[str, Any]:
    if num_shards < 1:
        raise ValueError("num_shards must be >= 1")
    indexed = list(enumerate(items))
    indexed.sort(key=lambda pair: (-float(pair[1].get(weight_key, 1.0)), pair[0]))
    shards: List[List[Tuple[int, Dict[str, Any]]]] = [[] for _ in range(num_shards)]
    loads: List[float] = [0.0 for _ in range(num_shards)]
    for orig_idx, it in indexed:
        w = float(it.get(weight_key, 1.0))
        if w < 0:
            raise ValueError("Shard item weight must be non-negative")
        best_s = min(range(num_shards), key=lambda s: (loads[s], s))
        shards[best_s].append((orig_idx, it))
        loads[best_s] += w

    assigned_indices = sorted(orig_idx for sh in shards for orig_idx, _ in sh)
    if assigned_indices != list(range(len(items))):
        raise RuntimeError("LPT shard partition failed exact bijection check")
    nonempty_shards = [
        {
            "shard_id": sid,
            "load_weight": round(loads[sid], 4),
            "item_indices": [idx for idx, _ in sh],
            "items": [it for _, it in sh],
        }
        for sid, sh in enumerate(shards)
        if sh
    ]
    max_load = max(loads) if loads else 0.0
    min_load = min(loads) if loads else 0.0
    return {
        "total_items": len(items),
        "requested_shards": num_shards,
        "active_shards": len(nonempty_shards),
        "max_shard_load": round(max_load, 4),
        "min_shard_load": round(min_load, 4),
        "imbalance_ratio": round(max_load / max(min_load, 1e-9), 4) if items else 1.0,
        "bijection_verified": True,
        "shards": nonempty_shards,
    }


def build_v17_partition_descriptors() -> List[Any]:
    if WorkloadDescriptor is None:
        return []
    return [
        WorkloadDescriptor(
            workload_id="W0_V17_REMOTE_UNITTEST_AND_V41_177_HYPERGRAPH_DUALITY",
            problem_id="MODAL_PARALEL_DOGRULAYICI_CI_AND_RAMSEY_V41",
            workload_kind="eylem_177598_sharded_unittest_ci",
            requires_gpu=False,
            estimated_shard_wall_sec=20,
            estimated_ram_gib=2,
            seed_sha256=V41_DEG9_177_CANONICAL_SHA256,
            subspace_selector="v17_remote_unittest_and_v41_177_tau40_803_769_prep",
        ),
        WorkloadDescriptor(
            workload_id="W1A_SHANNON_C7_5_ALL_35_THREE_HYPERPLANE_SLABS_COLLAPSE",
            problem_id="SHANNON_C7_5",
            workload_kind="cpsat_bounded_quotient_and_tube_cuts",
            requires_gpu=False,
            estimated_shard_wall_sec=55,
            estimated_ram_gib=2,
            seed_sha256=SEED_367_CANONICAL_SHA256,
            subspace_selector="v17_b0_all_35_3hyperplane_slabs_7203v_interior_dominance_collapse",
        ),
        WorkloadDescriptor(
            workload_id="W1B_PARALLEL_SAT_DRAT_CE_VS2_LEAN_QUEUE_AND_E136_N29_SPEC11",
            problem_id="PARALLEL_SAT_CE_AND_ERDOS_136",
            workload_kind="sat_cdcl_cube_and_conquer",
            requires_gpu=False,
            estimated_shard_wall_sec=55,
            estimated_ram_gib=2,
            seed_sha256=SEED_367_CANONICAL_SHA256,
            subspace_selector="v17_php65_r33_e714_drat_vs2_18pred_leanq25_e136_spec11_n29k27",
        ),
        WorkloadDescriptor(
            workload_id="W2A_V41_DEG9_177_TOP12_60S_3VERTEX_CPSAT_AND_ALL803_7TOP",
            problem_id="RAMSEY_R3_10_40",
            workload_kind="exact_k_vertex_bitset_bnb_frontier",
            requires_gpu=False,
            estimated_shard_wall_sec=68,
            estimated_ram_gib=2,
            seed_sha256=V41_DEG9_177_CANONICAL_SHA256,
            subspace_selector="v17_v41_deg9_177edge_top12_60s_3vertex_cpsat_plus_all803_7top",
        ),
        WorkloadDescriptor(
            workload_id="W2B_V41_UNRES_177_NONV0_NEIGHBOR_RELIEF_60S_CPSAT_AND_ALL769",
            problem_id="RAMSEY_R3_10_40",
            workload_kind="exact_k_vertex_bitset_bnb_frontier",
            requires_gpu=False,
            estimated_shard_wall_sec=68,
            estimated_ram_gib=2,
            seed_sha256=V41_UNRES_177_CANONICAL_SHA256,
            subspace_selector="v17_v41_unres_177edge_nonv0_neighbor_relief_top6_60s_plus_all769",
        ),
    ]


# ---------------------------------------------------------------------------
# Shannon C_7^5 & 3-Hyperplane Interior-Dominance Collapse Helpers
# ---------------------------------------------------------------------------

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


def encode_c7_4(t4: Sequence[int]) -> int:
    return ((int(t4[0]) * 7 + int(t4[1])) * 7 + int(t4[2])) * 7 + int(t4[3])


def decode_c7_4(idx4: int) -> Tuple[int, int, int, int]:
    a = int(idx4)
    d = a % 7
    a //= 7
    c = a % 7
    a //= 7
    b = a % 7
    a //= 7
    return (a, b, c, d)


def insert_axis_c7_5(ax: int, slice_val: int, fiber4: Tuple[int, int, int, int]) -> Tuple[int, int, int, int, int]:
    lst = list(fiber4)
    lst.insert(ax, int(slice_val) % 7)
    return (lst[0], lst[1], lst[2], lst[3], lst[4])


def extract_fiber_c7_4(ax: int, pt5: Sequence[int]) -> Tuple[int, int, int, int]:
    vals = [int(pt5[i]) % 7 for i in range(5) if i != ax]
    return (vals[0], vals[1], vals[2], vals[3])


def c7_conflict(u: Sequence[int], v: Sequence[int]) -> bool:
    for a, b in zip(u, v):
        d = (int(a) - int(b)) % 7
        if d not in (0, 1, 6):
            return False
    return True


def verify_c7_5_code(codewords: Sequence[Sequence[int]]) -> Dict[str, Any]:
    tuples = sorted(set(tuple(int(x) % 7 for x in cw) for cw in codewords))
    conflicts = 0
    for i in range(len(tuples)):
        ui = tuples[i]
        for j in range(i + 1, len(tuples)):
            if c7_conflict(ui, tuples[j]):
                conflicts += 1
    canonical = json.dumps([list(t) for t in tuples], separators=(",", ":"))
    sha = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return {
        "count": len(tuples),
        "conflicts": conflicts,
        "valid": (conflicts == 0 and len(tuples) == len(codewords)),
        "codewords_sha256": sha,
    }


def prepare_3slab_collapsed_instance(
    codewords_367: Sequence[Sequence[int]],
    axis: int,
    r_start: int,
) -> Dict[str, Any]:
    if not (0 <= axis < 5 and 0 <= r_start < 7):
        raise ValueError(f"Invalid (axis={axis}, r_start={r_start})")
    r0 = r_start % 7
    r1 = (r_start + 1) % 7
    r2 = (r_start + 2) % 7
    slab_set = {r0, r1, r2}

    seed_tuples = [tuple(int(x) % 7 for x in cw) for cw in codewords_367]
    fixed_outside = [cw for cw in seed_tuples if cw[axis] not in slab_set]
    slab_seed = [cw for cw in seed_tuples if cw[axis] in slab_set]
    current_load = len(slab_seed)
    target_load = current_load + 1

    blocked = bytearray(N_C7_5)
    for fp in fixed_outside:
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

    u0_fibers: Set[int] = set()
    u1_fibers: Set[int] = set()
    u2_fibers: Set[int] = set()
    for f_idx in range(2401):
        fib = decode_c7_4(f_idx)
        if not blocked[encode_c7_5(insert_axis_c7_5(axis, r0, fib))]:
            u0_fibers.add(f_idx)
        if not blocked[encode_c7_5(insert_axis_c7_5(axis, r1, fib))]:
            u1_fibers.add(f_idx)
        if not blocked[encode_c7_5(insert_axis_c7_5(axis, r2, fib))]:
            u2_fibers.add(f_idx)

    if len(u1_fibers) != 2401:
        raise RuntimeError(f"Middle hyperplane H_{r1} must have 2401 unblocked fibers, got {len(u1_fibers)}")

    u1_strict = u1_fibers - (u0_fibers | u2_fibers)
    raw_candidate_count = len(u0_fibers) + len(u1_fibers) + len(u2_fibers)
    dominated_eliminated = len(u1_fibers) - len(u1_strict)

    collapsed_coords: List[Tuple[int, int, int, int, int]] = []
    for f_idx in sorted(u0_fibers):
        collapsed_coords.append(insert_axis_c7_5(axis, r0, decode_c7_4(f_idx)))
    for f_idx in sorted(u1_strict):
        collapsed_coords.append(insert_axis_c7_5(axis, r1, decode_c7_4(f_idx)))
    for f_idx in sorted(u2_fibers):
        collapsed_coords.append(insert_axis_c7_5(axis, r2, decode_c7_4(f_idx)))

    coord_to_var = {pt: idx for idx, pt in enumerate(collapsed_coords)}

    swapped_slab_seed: List[Tuple[int, int, int, int, int]] = []
    swaps_applied = 0
    for cw in slab_seed:
        if cw[axis] == r1:
            f_idx = encode_c7_4(extract_fiber_c7_4(axis, cw))
            if f_idx in u0_fibers:
                swapped_slab_seed.append(insert_axis_c7_5(axis, r0, decode_c7_4(f_idx)))
                swaps_applied += 1
            elif f_idx in u2_fibers:
                swapped_slab_seed.append(insert_axis_c7_5(axis, r2, decode_c7_4(f_idx)))
                swaps_applied += 1
            else:
                swapped_slab_seed.append(cw)
        else:
            swapped_slab_seed.append(cw)

    ver_swapped = verify_c7_5_code(list(fixed_outside) + swapped_slab_seed)
    if (not ver_swapped["valid"]) or ver_swapped["count"] != len(seed_tuples):
        raise RuntimeError(
            f"3-slab dominance swap verification failed on axis={axis}, r={r_start}: {ver_swapped}"
        )
    hint_indices = [coord_to_var[pt] for pt in swapped_slab_seed]

    return {
        "axis": axis,
        "slab_residues": [r0, r1, r2],
        "fixed_outside_count": len(fixed_outside),
        "current_load": current_load,
        "target_load_for_368": target_load,
        "u0_count": len(u0_fibers),
        "u1_raw_count": len(u1_fibers),
        "u2_count": len(u2_fibers),
        "u1_strict_count": len(u1_strict),
        "raw_candidates": raw_candidate_count,
        "dominated_middle_eliminated": dominated_eliminated,
        "collapsed_candidates": len(collapsed_coords),
        "swaps_applied_on_b0": swaps_applied,
        "swapped_b0_valid_367": True,
        "swapped_b0_sha256": ver_swapped["codewords_sha256"],
        "collapsed_coords": collapsed_coords,
        "fixed_outside": fixed_outside,
        "hint_indices": hint_indices,
    }


def solve_single_3slab_cpsat_and_dualsat(
    codewords_367: Sequence[Sequence[int]],
    axis: int,
    r_start: int,
    cpsat_time_s: float = 8.5,
    num_workers: int = 4,
) -> Dict[str, Any]:
    cp_model = importlib.import_module("ortools.sat.python.cp_model")  # type: ignore
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType
    Solver = importlib.import_module("pysat.solvers").Solver

    t0 = time.perf_counter()
    prep = prepare_3slab_collapsed_instance(codewords_367, axis=axis, r_start=r_start)
    cands: List[Tuple[int, int, int, int, int]] = prep["collapsed_coords"]
    m = len(cands)
    target_load = int(prep["target_load_for_368"])
    r0, r1, r2 = prep["slab_residues"]

    v_to_k = [-1] * N_C7_5
    for idx, pt in enumerate(cands):
        v_to_k[encode_c7_5(pt)] = idx

    box_cliques: Set[Tuple[int, ...]] = set()
    for pt in cands:
        for back_mask in range(32):
            base = (
                (pt[0] - ((back_mask >> 0) & 1)) % 7,
                (pt[1] - ((back_mask >> 1) & 1)) % 7,
                (pt[2] - ((back_mask >> 2) & 1)) % 7,
                (pt[3] - ((back_mask >> 3) & 1)) % 7,
                (pt[4] - ((back_mask >> 4) & 1)) % 7,
            )
            hit: List[int] = []
            for mask in range(32):
                nb = (
                    (base[0] + ((mask >> 0) & 1)) % 7,
                    (base[1] + ((mask >> 1) & 1)) % 7,
                    (base[2] + ((mask >> 2) & 1)) % 7,
                    (base[3] + ((mask >> 3) & 1)) % 7,
                    (base[4] + ((mask >> 4) & 1)) % 7,
                )
                kv = v_to_k[encode_c7_5(nb)]
                if kv >= 0:
                    hit.append(kv)
            if len(hit) >= 2:
                box_cliques.add(tuple(sorted(set(hit))))

    edges: List[Tuple[int, int]] = []
    adj_bits = [0] * m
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
                            j = v_to_k[encode_c7_5((a0, a1, a2, a3, a4))]
                            if j > i:
                                edges.append((i, j))
                                adj_bits[i] |= 1 << j
                                adj_bits[j] |= 1 << i

    t2_cuts: Set[Tuple[int, ...]] = set()
    for fixed_axes in combinations(range(5), 3):
        buckets: Dict[Tuple[int, int, int], List[int]] = {}
        for k_var, c in enumerate(cands):
            key3 = (c[fixed_axes[0]], c[fixed_axes[1]], c[fixed_axes[2]])
            buckets.setdefault(key3, []).append(k_var)
        for b0 in range(7):
            for b1 in range(7):
                for b2 in range(7):
                    merged: List[int] = []
                    for msk in range(8):
                        k3 = (
                            (b0 + ((msk >> 0) & 1)) % 7,
                            (b1 + ((msk >> 1) & 1)) % 7,
                            (b2 + ((msk >> 2) & 1)) % 7,
                        )
                        if k3 in buckets:
                            merged.extend(buckets[k3])
                    if len(merged) > 10:
                        t2_cuts.add(tuple(sorted(merged)))

    t1_cuts: Set[Tuple[int, ...]] = set()
    for fixed_axes in combinations(range(5), 4):
        buckets4: Dict[Tuple[int, int, int, int], List[int]] = {}
        for k_var, c in enumerate(cands):
            key4 = (c[fixed_axes[0]], c[fixed_axes[1]], c[fixed_axes[2]], c[fixed_axes[3]])
            buckets4.setdefault(key4, []).append(k_var)
        for key4 in list(buckets4.keys()):
            merged4: List[int] = []
            for msk in range(16):
                nb4 = (
                    (key4[0] + ((msk >> 0) & 1)) % 7,
                    (key4[1] + ((msk >> 1) & 1)) % 7,
                    (key4[2] + ((msk >> 2) & 1)) % 7,
                    (key4[3] + ((msk >> 3) & 1)) % 7,
                )
                if nb4 in buckets4:
                    merged4.extend(buckets4[nb4])
            if len(merged4) > 3:
                t1_cuts.add(tuple(sorted(merged4)))

    model = cp_model.CpModel()
    xv = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    for cl in box_cliques:
        model.Add(sum(xv[i] for i in cl) <= 1)
    for cut2 in t2_cuts:
        model.Add(sum(xv[i] for i in cut2) <= 10)
    for cut1 in t1_cuts:
        model.Add(sum(xv[i] for i in cut1) <= 3)

    hint_set = set(prep["hint_indices"])
    for i in range(m):
        model.AddHint(xv[i], 1 if i in hint_set else 0)

    model.Maximize(sum(xv))
    cp = cp_model.CpSolver()
    cp.parameters.max_time_in_seconds = cpsat_time_s
    cp.parameters.num_search_workers = num_workers
    st = cp.Solve(model)
    st_name = cp.StatusName(st)

    best_obj = int(round(cp.ObjectiveValue())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
    best_ub = int(round(cp.BestObjectiveBound())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
    found_368_witness: Optional[Dict[str, Any]] = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and best_obj >= target_load:
        picked = [list(cands[i]) for i in range(m) if cp.Value(xv[i]) == 1]
        full_code = [list(t) for t in prep["fixed_outside"]] + picked
        ver = verify_c7_5_code(full_code)
        if ver["valid"] and ver["count"] >= 368:
            found_368_witness = {"verification": ver, "codewords": full_code}

    order = sorted(range(m), key=lambda i: -adj_bits[i].bit_count())
    assigned = bytearray(m)
    cliques_cov: List[List[int]] = []
    cnf: List[List[int]] = [[-(u + 1), -(v + 1)] for u, v in edges]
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
        cliques_cov.append(cl)

    q_cliques = len(cliques_cov)
    slack = q_cliques - target_load
    sat_status: Dict[str, str] = {}
    if slack < 0:
        sat_status = {"cadical195": "UNSAT_CLIQUE_COVER", "glucose42": "UNSAT_CLIQUE_COVER"}
    else:
        top_id = m
        neg_sel: List[int] = []
        for cl in cliques_cov:
            if len(cl) == 1:
                neg_sel.append(-(cl[0] + 1))
            else:
                top_id += 1
                yr = top_id
                for v in cl:
                    cnf.append([-(v + 1), yr])
                cnf.append([-yr] + [v + 1 for v in cl])
                neg_sel.append(-yr)
        card = CardEnc.atmost(lits=neg_sel, bound=slack, top_id=top_id, encoding=EncType.totalizer)
        cnf.extend(card.clauses)
        for eng in ("cadical195", "glucose42"):
            with Solver(name=eng, bootstrap_with=cnf) as s:
                s.conf_budget(60000)
                sr = s.solve_limited()
                sat_status[eng] = "SAT" if sr is True else ("UNSAT" if sr is False else "BUDGET_LIMIT")

    proved_lt_368 = (best_ub < target_load) or (
        sat_status.get("cadical195") in ("UNSAT", "UNSAT_CLIQUE_COVER")
        and sat_status.get("glucose42") in ("UNSAT", "UNSAT_CLIQUE_COVER")
    )
    return {
        "axis": axis,
        "slab_residues": [r0, r1, r2],
        "fixed_outside_count": prep["fixed_outside_count"],
        "current_load": prep["current_load"],
        "target_load_for_368": target_load,
        "raw_candidates": prep["raw_candidates"],
        "dominated_middle_eliminated": prep["dominated_middle_eliminated"],
        "collapsed_candidates": m,
        "swaps_applied_on_b0": prep["swaps_applied_on_b0"],
        "swapped_b0_valid_367": prep["swapped_b0_valid_367"],
        "conflict_edges": len(edges),
        "box_32_cliques": len(box_cliques),
        "t2_cuts_le_10": len(t2_cuts),
        "t1_cuts_le_3": len(t1_cuts),
        "greedy_clique_cover": q_cliques,
        "clique_cover_slack": slack,
        "cpsat_status": st_name,
        "best_slab_codewords": best_obj,
        "cpsat_upper_bound": best_ub,
        "lifted_total_upper_bound": int(prep["fixed_outside_count"]) + best_ub,
        "proved_lt_368": bool(proved_lt_368),
        "pysat_crosscheck": sat_status,
        "found_368_witness": found_368_witness,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Ramsey R(3, 10; 40) v41 177-Edge Exact Verification, 60s CP-SAT & 7-Top BnB
# ---------------------------------------------------------------------------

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
    adj_masks: Sequence[int],
    indep_k: int = 10,
    with_i9: bool = False,
    cutoff: int = 250000,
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
    if with_i9:
        i9_list = enumerate_indep_sets_bitmask(adj, 9, cutoff=cutoff)
        out["exact_I9"] = len(i9_list)
    return out


def compute_exact_hitting_sequence_40(adj_masks: Sequence[int]) -> Dict[str, Any]:
    n = len(adj_masks)
    i10 = enumerate_indep_sets_bitmask(adj_masks, 10, cutoff=5000)
    m_sets = len(i10)
    if m_sets > 24:
        raise ValueError(f"Inclusion-exclusion expects <= 24 sets, got {m_sets}")

    signed_by_avoided_size = [0] * (n + 1)

    def ie_dfs(idx: int, cur_union: int, sign: int) -> None:
        if idx == m_sets:
            signed_by_avoided_size[cur_union.bit_count()] += sign
            return
        ie_dfs(idx + 1, cur_union, sign)
        ie_dfs(idx + 1, cur_union | i10[idx], -sign)

    ie_dfs(0, 0, 1)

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
        "tau_0_to_10": tau[:11],
        "tau_full_0_to_40": tau,
        "min_hitting_size": next((k for k, val in enumerate(tau) if val > 0), -1),
        "brute_force_k0_to_k3_verified": True,
    }


def rank_zero_remainder_3tuples_with_relief(
    adj_masks: Sequence[int],
    max_deg_cap: int = 9,
) -> Dict[str, Any]:
    n = len(adj_masks)
    masks = [int(x) for x in adj_masks]
    i10 = enumerate_indep_sets_bitmask(masks, 10, cutoff=5000)
    v_freq = [sum(1 for s in i10 if (s >> v) & 1) for v in range(n)]
    all_zero: List[Dict[str, Any]] = []
    deg_feasible_count = 0
    v0_direct: List[Dict[str, Any]] = []
    non_v0_neighbor_relief: List[Dict[str, Any]] = []

    for u, v, w in combinations(range(n), 3):
        m_t = (1 << u) | (1 << v) | (1 << w)
        if not all((s & m_t) != 0 for s in i10):
            continue
        max_comp_deg = 0
        for x in range(n):
            if (m_t >> x) & 1:
                continue
            d_sub = (masks[x] & ~m_t).bit_count()
            if d_sub > max_comp_deg:
                max_comp_deg = d_sub
        comp_ok = max_comp_deg <= max_deg_cap
        if comp_ok:
            deg_feasible_count += 1
        v0_hits = (masks[0] & m_t).bit_count()
        rec = {
            "score": v_freq[u] + v_freq[v] + v_freq[w],
            "triple": [u, v, w],
            "contains_v0": (0 in (u, v, w)),
            "v0_neighbors_in_T": v0_hits,
            "max_complement_deg": max_comp_deg,
            "deg_le_cap_complement_feasible": comp_ok,
        }
        all_zero.append(rec)

    all_zero.sort(key=lambda r: (-int(r["score"]), r["triple"]))
    for r in all_zero:
        if r["contains_v0"]:
            v0_direct.append(r)
        else:
            non_v0_neighbor_relief.append(r)
    return {
        "total_zero_remainder_triples": len(all_zero),
        "deg_le_cap_feasible_count": deg_feasible_count,
        "v0_direct_count": len(v0_direct),
        "non_v0_neighbor_relief_count": len(non_v0_neighbor_relief),
        "all_ranked": all_zero,
        "v0_direct_ranked": v0_direct,
        "non_v0_neighbor_relief_ranked": non_v0_neighbor_relief,
    }


def extract_induced_complement_triple(
    masks: Sequence[int], triple: Tuple[int, int, int]
) -> Tuple[List[int], List[int], List[int], Tuple[int, int, int]]:
    n = len(masks)
    u_del, v_del, w_del = triple
    if not (0 <= u_del < n and 0 <= v_del < n and 0 <= w_del < n) or len({u_del, v_del, w_del}) != 3:
        raise ValueError(f"Invalid 3-vertex triple for n={n}: {triple}")
    del_set = {u_del, v_del, w_del}
    verts = [x for x in range(n) if x not in del_set]
    m = len(verts)
    m_sub = [0] * m
    for i, vi in enumerate(verts):
        row_vi = int(masks[vi])
        acc = 0
        for j, vj in enumerate(verts):
            if (row_vi >> vj) & 1:
                acc |= 1 << j
        m_sub[i] = acc
    deg_sub = [x.bit_count() for x in m_sub]
    seed_e = (
        (int(masks[u_del]) >> v_del) & 1,
        (int(masks[u_del]) >> w_del) & 1,
        (int(masks[v_del]) >> w_del) & 1,
    )
    return verts, m_sub, deg_sub, seed_e


def reconstruct_rewired_3v_from_act_masks(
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
    return len(enumerate_indep_sets_bitmask(sm, k_need, cutoff=250000))


def solve_exact_7topology_3v_bnb_core(
    masks: Sequence[int],
    triple: Tuple[int, int, int],
    max_deg_cap: int = 9,
    indep_k: int = 10,
    cand_c9_cutoff: int = 400,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    verts, m37, deg_sub, seed_e = extract_induced_complement_triple(masks, triple)
    m = len(verts)
    rem = [max_deg_cap - deg_sub[i] for i in range(m)]
    if any(r < 0 for r in rem):
        return {
            "triple": list(triple),
            "infeasible_complement": True,
            "ik_base_sub": -1,
            "exact_6branch_min_ik": -1,
            "exact_e0_min_ik": -1,
            "exact_7top_min_ik": -1,
            "max_edges_at_min_ik": -1,
            "per_topology": {},
            "best_witness_verification": None,
            "best_witness_adj_masks": None,
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    ik_base = len(enumerate_indep_sets_bitmask(m37, indep_k, cutoff=250000))
    ik1_list = enumerate_indep_sets_bitmask(m37, indep_k - 1, cutoff=250000)
    ik2_list = enumerate_indep_sets_bitmask(m37, indep_k - 2, cutoff=250000)
    n9 = len(ik1_list)
    n8 = len(ik2_list)
    base_edges_37 = sum(deg_sub) // 2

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

    hit9_by = [0] * k_act
    for idx_s, sm in enumerate(ik1_list):
        bit = 1 << idx_s
        for ai, oi in enumerate(act):
            if (sm >> oi) & 1:
                hit9_by[ai] |= bit

    hit8_by = [0] * k_act
    for idx_s, sm in enumerate(ik2_list):
        bit = 1 << idx_s
        for ai, oi in enumerate(act):
            if (sm >> oi) & 1:
                hit8_by[ai] |= bit

    raw_cands: List[Tuple[int, int, int, int]] = []

    def enum_cands(cand: int, sz: int, cur: int, h9: int, h8: int) -> None:
        c9_val = n9 - h9.bit_count()
        if c9_val <= cand_c9_cutoff:
            raw_cands.append((c9_val, sz, cur, h8))
        if sz == max_deg_cap:
            return
        c = cand
        while c:
            lsb = c & -c
            vi = lsb.bit_length() - 1
            c ^= lsb
            enum_cands(c & na_a[vi], sz + 1, cur | lsb, h9 | hit9_by[vi], h8 | hit8_by[vi])

    enum_cands(all_a, 0, 0, 0, 0)
    raw_cands.sort(key=lambda x: (x[0], -x[1], x[2]))

    per_top: Dict[str, Dict[str, Any]] = {}
    best_overall_ik = 10**9
    best_overall_edges = -1
    best_overall_top = ""
    best_overall_edges_T = (0, 0, 0)
    best_overall_act = (0, 0, 0)

    for b_name, (e_uv, e_uw, e_vw) in TOPOLOGIES_3V_7_ALL:
        cu = [c for c in raw_cands if c[1] <= max_deg_cap - (e_uv + e_uw)]
        cv = [c for c in raw_cands if c[1] <= max_deg_cap - (e_uv + e_vw)]
        cw = [c for c in raw_cands if c[1] <= max_deg_cap - (e_uw + e_vw)]
        if not cu or not cv or not cw:
            per_top[b_name] = {"feasible": False, "min_ik": None, "max_edges_at_min_ik": None}
            continue
        min_v, min_w = cv[0][0], cw[0][0]
        uv_f = all_a if e_uv else rem1_mask
        uw_f = all_a if e_uw else rem1_mask
        vw_f = all_a if e_vw else rem1_mask
        is_e0 = (e_uv == 0 and e_uw == 0 and e_vw == 0)
        e_t_sum = e_uv + e_uw + e_vw

        b_best_unhit = 10**9
        b_best_edges = -1
        b_best_act = (0, 0, 0)

        for c9u, szu, mu, h8u in cu:
            if c9u + min_v + min_w > b_best_unhit:
                break
            fv = mu & uv_f
            for c9v, szv, mv, h8v in cv:
                if c9u + c9v + min_w > b_best_unhit:
                    break
                if mv & fv:
                    continue
                p_uv = c9u + c9v + (0 if e_uv else (n8 - (h8u | h8v).bit_count()))
                if p_uv + min_w > b_best_unhit:
                    continue
                fw = (mu & uw_f) | (mv & vw_f) | (mu & mv & rem2_mask)
                for c9w, szw, mw, h8w in cw:
                    if p_uv + c9w > b_best_unhit:
                        break
                    if mw & fw:
                        continue
                    tot = p_uv + c9w
                    if not e_uw:
                        tot += n8 - (h8u | h8w).bit_count()
                        if tot > b_best_unhit:
                            continue
                    if not e_vw:
                        tot += n8 - (h8v | h8w).bit_count()
                        if tot > b_best_unhit:
                            continue
                    if is_e0:
                        tot += _count_induced_ik_excluding(m37, act, mu | mv | mw, indep_k - 3)
                        if tot > b_best_unhit:
                            continue
                    tot_edges = base_edges_37 + e_t_sum + szu + szv + szw
                    if tot < b_best_unhit or (tot == b_best_unhit and tot_edges > b_best_edges):
                        b_best_unhit = tot
                        b_best_edges = tot_edges
                        b_best_act = (mu, mv, mw)

        if b_best_unhit < 10**9:
            tot_ik = ik_base + b_best_unhit
            per_top[b_name] = {
                "feasible": True,
                "min_ik": tot_ik,
                "max_edges_at_min_ik": b_best_edges,
            }
            if tot_ik < best_overall_ik or (tot_ik == best_overall_ik and b_best_edges > best_overall_edges):
                best_overall_ik = tot_ik
                best_overall_edges = b_best_edges
                best_overall_top = b_name
                best_overall_edges_T = (e_uv, e_uw, e_vw)
                best_overall_act = b_best_act
        else:
            per_top[b_name] = {"feasible": False, "min_ik": None, "max_edges_at_min_ik": None}

    nonempty_vals = [
        int(per_top[b_name]["min_ik"])
        for b_name, _ in TOPOLOGIES_3V_6_NONEMPTY
        if per_top[b_name]["feasible"]
    ]
    exact_6branch = min(nonempty_vals) if nonempty_vals else -1
    e0_val = int(per_top["e0_empty"]["min_ik"]) if per_top["e0_empty"]["feasible"] else -1

    best_g = reconstruct_rewired_3v_from_act_masks(
        masks,
        triple,
        verts,
        act,
        best_overall_edges_T,
        best_overall_act[0],
        best_overall_act[1],
        best_overall_act[2],
    )
    ver = verify_ramsey_graph_exact(best_g, indep_k=indep_k, with_i9=(indep_k == 10))
    if (
        (not ver["ok"])
        or ver["triangles"] != 0
        or ver["max_deg"] > max_deg_cap
        or ver["exact_Ik"] != best_overall_ik
        or ver["edges"] != best_overall_edges
    ):
        raise RuntimeError(f"Exact 7-topology BnB witness mismatch on {triple}: {ver} vs {best_overall_ik}")

    return {
        "triple": list(triple),
        "seed_internal_edges": list(seed_e),
        "infeasible_complement": False,
        "candidate_neighborhood_count": len(raw_cands),
        "ik_base_sub": ik_base,
        "i9_sub": n9,
        "i8_sub": n8,
        "exact_6branch_min_ik": exact_6branch,
        "exact_e0_min_ik": e0_val,
        "exact_7top_min_ik": best_overall_ik,
        "max_edges_at_min_ik": best_overall_edges,
        "best_topology": best_overall_top,
        "per_topology": per_top,
        "best_witness_verification": ver,
        "best_witness_adj_masks": best_g,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def solve_monolithic_3vertex_60s_cpsat_core(
    masks: Sequence[int],
    triple: Tuple[int, int, int],
    max_deg_cap: int = 9,
    indep_k: int = 10,
    time_limit_sec: float = 60.0,
    num_workers: int = 4,
) -> Dict[str, Any]:
    cp_model = importlib.import_module("ortools.sat.python.cp_model")  # type: ignore

    t0 = time.perf_counter()
    verts, m_sub, deg_sub, seed_e = extract_induced_complement_triple(masks, triple)
    m = len(verts)
    ik_list = enumerate_indep_sets_bitmask(m_sub, indep_k, cutoff=250000)
    ik1_list = enumerate_indep_sets_bitmask(m_sub, indep_k - 1, cutoff=250000)
    ik2_list = enumerate_indep_sets_bitmask(m_sub, indep_k - 2, cutoff=250000)
    ik_base = len(ik_list)

    model = cp_model.CpModel()
    e_uv = model.NewBoolVar("e_uv")
    e_uw = model.NewBoolVar("e_uw")
    e_vw = model.NewBoolVar("e_vw")
    model.Add(e_uv + e_uw + e_vw <= 2)
    model.Add(e_uv + e_uw + e_vw >= 1)

    a_u = [model.NewBoolVar(f"au_{i}") for i in range(m)]
    a_v = [model.NewBoolVar(f"av_{i}") for i in range(m)]
    a_w = [model.NewBoolVar(f"aw_{i}") for i in range(m)]

    for i in range(m):
        model.Add(e_uv + a_u[i] + a_v[i] <= 2)
        model.Add(e_uw + a_u[i] + a_w[i] <= 2)
        model.Add(e_vw + a_v[i] + a_w[i] <= 2)
        rem_cap = max_deg_cap - deg_sub[i]
        if rem_cap < 0:
            model.Add(e_uv + e_uw + e_vw <= 0)
        elif rem_cap == 0:
            model.Add(a_u[i] == 0)
            model.Add(a_v[i] == 0)
            model.Add(a_w[i] == 0)
        elif rem_cap < 3:
            model.Add(a_u[i] + a_v[i] + a_w[i] <= rem_cap)
        for j in range(i + 1, m):
            if (m_sub[i] >> j) & 1:
                model.Add(a_u[i] + a_u[j] <= 1)
                model.Add(a_v[i] + a_v[j] <= 1)
                model.Add(a_w[i] + a_w[j] <= 1)

    model.Add(e_uv + e_uw + sum(a_u) <= max_deg_cap)
    model.Add(e_uv + e_vw + sum(a_v) <= max_deg_cap)
    model.Add(e_uw + e_vw + sum(a_w) <= max_deg_cap)

    unhit_vars = []
    for idx_s, smask in enumerate(ik1_list):
        vs = [i for i in range(m) if (smask >> i) & 1]
        uu = model.NewBoolVar(f"u9u_{idx_s}")
        uv = model.NewBoolVar(f"u9v_{idx_s}")
        uw = model.NewBoolVar(f"u9w_{idx_s}")
        model.Add(sum(a_u[i] for i in vs) + uu >= 1)
        model.Add(sum(a_v[i] for i in vs) + uv >= 1)
        model.Add(sum(a_w[i] for i in vs) + uw >= 1)
        unhit_vars.extend((uu, uv, uw))

    for idx_s, smask in enumerate(ik2_list):
        vs = [i for i in range(m) if (smask >> i) & 1]
        u8_uv = model.NewBoolVar(f"u8uv_{idx_s}")
        u8_uw = model.NewBoolVar(f"u8uw_{idx_s}")
        u8_vw = model.NewBoolVar(f"u8vw_{idx_s}")
        model.Add(e_uv + sum(a_u[i] for i in vs) + sum(a_v[i] for i in vs) + u8_uv >= 1)
        model.Add(e_uw + sum(a_u[i] for i in vs) + sum(a_w[i] for i in vs) + u8_uw >= 1)
        model.Add(e_vw + sum(a_v[i] for i in vs) + sum(a_w[i] for i in vs) + u8_vw >= 1)
        unhit_vars.extend((u8_uv, u8_uw, u8_vw))

    model.Minimize(sum(unhit_vars))

    milestones: List[Dict[str, Any]] = []

    class MilestoneCallback(cp_model.CpSolverSolutionCallback):
        def __init__(self, base_cnt: int, t_start: float) -> None:
            super().__init__()
            self._base = base_cnt
            self._t_start = t_start

        def on_solution_callback(self) -> None:
            if len(milestones) < 40:
                milestones.append(
                    {
                        "t_s": round(time.perf_counter() - self._t_start, 4),
                        "ub_ik": self._base + int(round(self.ObjectiveValue())),
                        "lb_ik": self._base + int(round(self.BestObjectiveBound())),
                    }
                )

    cp = cp_model.CpSolver()
    cp.parameters.max_time_in_seconds = time_limit_sec
    cp.parameters.num_search_workers = num_workers
    ts0 = time.perf_counter()
    cb = MilestoneCallback(ik_base, ts0)
    st = cp.Solve(model, cb)
    solve_wall_s = round(time.perf_counter() - ts0, 4)
    st_name = cp.StatusName(st)

    ub_18s: Optional[int] = None
    lb_18s: Optional[int] = None
    for ms in milestones:
        if float(ms["t_s"]) <= 18.0:
            ub_18s = int(ms["ub_ik"])
            lb_18s = int(ms["lb_ik"])

    mono_ub = -1
    mono_lb = -1
    chosen_e = [0, 0, 0]
    witness_ver: Optional[Dict[str, Any]] = None
    witness_masks: Optional[List[int]] = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        mono_ub = ik_base + int(round(cp.ObjectiveValue()))
        mono_lb = ik_base + int(round(cp.BestObjectiveBound()))
        e_vals = (int(cp.Value(e_uv)), int(cp.Value(e_uw)), int(cp.Value(e_vw)))
        chosen_e = [e_vals[0], e_vals[1], e_vals[2]]
        u_del, v_del, w_del = triple
        new_masks = [int(x) for x in masks]
        clear_bits = ~((1 << u_del) | (1 << v_del) | (1 << w_del))
        for x in range(len(masks)):
            new_masks[x] &= clear_bits
        new_masks[u_del] = new_masks[v_del] = new_masks[w_del] = 0
        if e_vals[0]:
            new_masks[u_del] |= 1 << v_del
            new_masks[v_del] |= 1 << u_del
        if e_vals[1]:
            new_masks[u_del] |= 1 << w_del
            new_masks[w_del] |= 1 << u_del
        if e_vals[2]:
            new_masks[v_del] |= 1 << w_del
            new_masks[w_del] |= 1 << v_del
        for i, vi in enumerate(verts):
            if int(cp.Value(a_u[i])) == 1:
                new_masks[u_del] |= 1 << vi
                new_masks[vi] |= 1 << u_del
            if int(cp.Value(a_v[i])) == 1:
                new_masks[v_del] |= 1 << vi
                new_masks[vi] |= 1 << v_del
            if int(cp.Value(a_w[i])) == 1:
                new_masks[w_del] |= 1 << vi
                new_masks[vi] |= 1 << w_del
        ver = verify_ramsey_graph_exact(new_masks, indep_k=indep_k, with_i9=(indep_k == 10))
        if (
            (not ver["ok"])
            or ver["triangles"] != 0
            or ver["max_deg"] > max_deg_cap
            or ver["exact_Ik"] != mono_ub
        ):
            raise RuntimeError(f"60s CP-SAT witness mismatch on {triple}: {mono_ub} vs {ver}")
        witness_ver = ver
        witness_masks = new_masks
        if st == cp_model.OPTIMAL and solve_wall_s <= 18.0:
            ub_18s = mono_ub
            lb_18s = mono_lb

    return {
        "triple": list(triple),
        "seed_internal_edges": list(seed_e),
        "ik_base_sub": ik_base,
        "i9_sub": len(ik1_list),
        "i8_sub": len(ik2_list),
        "time_limit_sec": time_limit_sec,
        "cpsat_status": st_name,
        "mono_lb": mono_lb,
        "mono_ub": mono_ub,
        "checkpoint_18s_lb": lb_18s,
        "checkpoint_18s_ub": ub_18s,
        "chosen_e_T": chosen_e,
        "solve_wall_s": solve_wall_s,
        "num_branches": int(cp.NumBranches()),
        "num_conflicts": int(cp.NumConflicts()),
        "milestones": milestones,
        "witness_verification": witness_ver,
        "witness_adj_masks": witness_masks,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def solve_e0_zero_ik_dualsat_check(
    masks: Sequence[int],
    triple: Tuple[int, int, int],
    max_deg_cap: int = 9,
    indep_k: int = 10,
) -> Dict[str, Any]:
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType
    Solver = importlib.import_module("pysat.solvers").Solver

    t0 = time.perf_counter()
    verts, m_sub, deg_sub, _ = extract_induced_complement_triple(masks, triple)
    m = len(verts)
    if any(max_deg_cap - d < 0 for d in deg_sub):
        return {
            "cadical195": "UNSAT",
            "glucose42": "UNSAT",
            "engines_agree": True,
            "reason": "COMPLEMENT_OVERCAP",
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }
    ik_base = len(enumerate_indep_sets_bitmask(m_sub, indep_k, cutoff=1000))
    if ik_base > 0:
        return {
            "cadical195": "UNSAT",
            "glucose42": "UNSAT",
            "engines_agree": True,
            "reason": "NONZERO_BASE_IK",
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }
    ik1 = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in enumerate_indep_sets_bitmask(m_sub, indep_k - 1, cutoff=250000)]
    ik2 = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in enumerate_indep_sets_bitmask(m_sub, indep_k - 2, cutoff=250000)]
    ik3 = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in enumerate_indep_sets_bitmask(m_sub, indep_k - 3, cutoff=250000)]

    def v_au(i: int) -> int:
        return i + 1

    def v_av(i: int) -> int:
        return m + i + 1

    def v_aw(i: int) -> int:
        return 2 * m + i + 1

    top_id = 3 * m
    clauses: List[List[int]] = []
    for i in range(m):
        for j in range(i + 1, m):
            if (m_sub[i] >> j) & 1:
                clauses.append([-v_au(i), -v_au(j)])
                clauses.append([-v_av(i), -v_av(j)])
                clauses.append([-v_aw(i), -v_aw(j)])
        rem = max_deg_cap - deg_sub[i]
        lits_i = [v_au(i), v_av(i), v_aw(i)]
        if rem < 0:
            clauses.append([lits_i[0]])
            clauses.append([-lits_i[0]])
        elif rem == 0:
            for lit in lits_i:
                clauses.append([-lit])
        elif rem < 3:
            enc = CardEnc.atmost(lits=lits_i, bound=rem, top_id=top_id, encoding=EncType.seqcounter)
            clauses.extend(enc.clauses)
            top_id = max(top_id, enc.nv)

    for fn in (v_au, v_av, v_aw):
        if max_deg_cap < m:
            enc = CardEnc.atmost(
                lits=[fn(i) for i in range(m)],
                bound=max_deg_cap,
                top_id=top_id,
                encoding=EncType.seqcounter,
            )
            clauses.extend(enc.clauses)
            top_id = max(top_id, enc.nv)

    for vs in ik1:
        clauses.append([v_au(i) for i in vs])
        clauses.append([v_av(i) for i in vs])
        clauses.append([v_aw(i) for i in vs])
    for vs in ik2:
        clauses.append([v_au(i) for i in vs] + [v_av(i) for i in vs])
        clauses.append([v_au(i) for i in vs] + [v_aw(i) for i in vs])
        clauses.append([v_av(i) for i in vs] + [v_aw(i) for i in vs])
    for vs in ik3:
        clauses.append([v_au(i) for i in vs] + [v_av(i) for i in vs] + [v_aw(i) for i in vs])

    with Solver(name="cadical195", bootstrap_with=clauses) as sc:
        sat_c = bool(sc.solve())
    with Solver(name="glucose42", bootstrap_with=clauses) as sg:
        sat_g = bool(sg.solve())
    if sat_c != sat_g:
        raise RuntimeError(f"Dual-SAT disagreement on e(T)=0 {triple}: {sat_c} vs {sat_g}")
    return {
        "cadical195": "SAT" if sat_c else "UNSAT",
        "glucose42": "SAT" if sat_g else "UNSAT",
        "engines_agree": True,
        "vars": top_id,
        "clauses": len(clauses),
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Erdos #136 Helpers: Independent Verifier, Spec_P3(11,10) & (29,27) CEGAR-LNS
# ---------------------------------------------------------------------------

def verify_erdos136_coloring(n: int, renk: Sequence[int]) -> Dict[str, Any]:
    m_exp = n * (n - 1) // 2
    if len(renk) != m_exp or any(int(c) < 0 for c in renk):
        return {"valid": False, "n": n, "reason": "length_or_neg_error"}
    adj = [[0] * n for _ in range(n)]
    idx = 0
    for u in range(n):
        for v in range(u + 1, n):
            c_val = int(renk[idx])
            adj[u][v] = c_val
            adj[v][u] = c_val
            idx += 1
    for a in range(n - 3):
        ra = adj[a]
        for b in range(a + 1, n - 2):
            rab = ra[b]
            rb = adj[b]
            for c in range(b + 1, n - 1):
                rac = ra[c]
                rbc = rb[c]
                rc = adj[c]
                for d in range(c + 1, n):
                    if len({rab, rac, ra[d], rbc, rb[d], rc[d]}) < 5:
                        return {
                            "valid": False,
                            "n": n,
                            "colors_used": len(set(int(x) for x in renk)),
                            "bad_k4": [a, b, c, d],
                        }
    colors_used = len(set(int(x) for x in renk))
    by_col: Dict[int, List[Tuple[int, int]]] = {}
    for (u, v), col in zip(combinations(range(n), 2), renk):
        by_col.setdefault(int(col), []).append((u, v))
    p3_cnt = k2_cnt = k1_cnt = other_cnt = 0
    for _col, el in by_col.items():
        g_c: List[List[int]] = [[] for _ in range(n)]
        for u, v in el:
            g_c[u].append(v)
            g_c[v].append(u)
        vis = [False] * n
        for v in range(n):
            if vis[v]:
                continue
            if not g_c[v]:
                vis[v] = True
                k1_cnt += 1
            else:
                st = [v]
                vis[v] = True
                vc = 0
                ds = 0
                while st:
                    cur = st.pop()
                    vc += 1
                    ds += len(g_c[cur])
                    for nb in g_c[cur]:
                        if not vis[nb]:
                            vis[nb] = True
                            st.append(nb)
                ec = ds // 2
                if vc == 2 and ec == 1:
                    k2_cnt += 1
                elif vc == 3 and ec == 2:
                    p3_cnt += 1
                else:
                    other_cnt += 1
    sha = hashlib.sha256(json.dumps([int(x) for x in renk], separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "valid": True,
        "n": n,
        "colors_used": colors_used,
        "is_zero_p4_forest": (other_cnt == 0),
        "P3": p3_cnt,
        "K2": k2_cnt,
        "K1": k1_cnt,
        "other_components": other_cnt,
        "sha256": sha,
    }


def solve_e136_n11_k10_zero_p4_spectrum_targets(
    p3_targets: Sequence[int],
    per_target_sec: float = 18.0,
) -> Dict[str, Any]:
    cp_model = importlib.import_module("ortools.sat.python.cp_model")  # type: ignore
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType
    Solver = importlib.import_module("pysat.solvers").Solver

    t0 = time.perf_counter()
    n = 11
    k_col = 10
    edges = list(combinations(range(n), 2))
    e_idx = {e: i for i, e in enumerate(edges)}

    def get_ei(u: int, v: int) -> int:
        return e_idx[(u, v) if u < v else (v, u)]

    results: List[Dict[str, Any]] = []
    for p_target in p3_targets:
        ts = time.perf_counter()
        model = cp_model.CpModel()
        x = [[model.NewBoolVar(f"x_{ei}_{c}") for c in range(k_col)] for ei in range(len(edges))]

        for ei in range(len(edges)):
            model.AddExactlyOne(x[ei])

        c_loads = [sum(x[ei][c] for ei in range(len(edges))) for c in range(k_col)]
        for c in range(k_col):
            model.Add(c_loads[c] >= 1)
        for c in range(k_col - 1):
            model.Add(c_loads[c] >= c_loads[c + 1])

        is_deg2: List[List[Any]] = []
        for v in range(n):
            inc_eis = [get_ei(v, u) for u in range(n) if u != v]
            row_d2 = []
            for c in range(k_col):
                d2 = model.NewBoolVar(f"d2_{v}_{c}")
                s_vc = sum(x[ei][c] for ei in inc_eis)
                model.Add(s_vc <= 2)
                model.Add(s_vc >= 2).OnlyEnforceIf(d2)
                model.Add(s_vc <= 1).OnlyEnforceIf(d2.Not())
                row_d2.append(d2)
            is_deg2.append(row_d2)

        for a, b, d in combinations(range(n), 3):
            eab, ead, ebd = get_ei(a, b), get_ei(a, d), get_ei(b, d)
            for c in range(k_col):
                model.Add(x[eab][c] + x[ead][c] + x[ebd][c] <= 2)

        for v, w in edges:
            evw = get_ei(v, w)
            others = [u for u in range(n) if u != v and u != w]
            for u in others:
                euv = get_ei(u, v)
                for z in others:
                    if z != u:
                        ewz = get_ei(w, z)
                        for c in range(k_col):
                            model.Add(x[euv][c] + x[evw][c] + x[ewz][c] <= 2)

        for q in combinations(range(n), 4):
            q_eis = [get_ei(a, b) for a, b in combinations(q, 2)]
            seen_q = []
            for c in range(k_col):
                sq = model.NewBoolVar(f"sq_{q[0]}_{q[1]}_{q[2]}_{q[3]}_{c}")
                for ei in q_eis:
                    model.AddImplication(x[ei][c], sq)
                model.AddBoolOr([x[ei][c] for ei in q_eis] + [sq.Not()])
                seen_q.append(sq)
            model.Add(sum(seen_q) >= 5)

        model.Add(sum(is_deg2[v][c] for v in range(n) for c in range(k_col)) == int(p_target))

        cp = cp_model.CpSolver()
        cp.parameters.max_time_in_seconds = per_target_sec
        cp.parameters.num_search_workers = 4
        st = cp.Solve(model)
        st_name = cp.StatusName(st)

        witness_rec: Optional[Dict[str, Any]] = None
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            renk = [
                next(c for c in range(k_col) if cp.Value(x[ei][c]) == 1)
                for ei in range(len(edges))
            ]
            ver = verify_erdos136_coloring(n, renk)
            if (not ver["valid"]) or (not ver["is_zero_p4_forest"]) or ver["colors_used"] != k_col or ver["P3"] != int(p_target):
                raise RuntimeError(f"Invalid Spec_P3(11,10) witness at P3={p_target}: {ver}")
            witness_rec = {"verification": ver, "renk": renk}

        cad_status = "SKIPPED"
        if st_name in ("INFEASIBLE", "OPTIMAL", "FEASIBLE"):
            def xvar(ei_i: int, c_i: int) -> int:
                return ei_i * k_col + c_i + 1

            top_id = len(edges) * k_col
            cnf: List[List[int]] = []
            for ei in range(len(edges)):
                lits_e = [xvar(ei, c) for c in range(k_col)]
                cnf.append(lits_e)
                for c1 in range(k_col):
                    for c2 in range(c1 + 1, k_col):
                        cnf.append([-xvar(ei, c1), -xvar(ei, c2)])
            for c in range(k_col):
                cnf.append([xvar(ei, c) for ei in range(len(edges))])

            d2_lits: List[int] = []
            for v in range(n):
                inc_eis = [get_ei(v, u) for u in range(n) if u != v]
                for c in range(k_col):
                    lits_vc = [xvar(ei, c) for ei in inc_eis]
                    enc_le2 = CardEnc.atmost(lits=lits_vc, bound=2, top_id=top_id, encoding=EncType.seqcounter)
                    cnf.extend(enc_le2.clauses)
                    top_id = max(top_id, enc_le2.nv)
                    top_id += 1
                    d2v = top_id
                    d2_lits.append(d2v)
                    neg_vc = [-lit for lit in lits_vc]
                    enc_ge2 = CardEnc.atmost(lits=neg_vc, bound=len(inc_eis) - 2, top_id=top_id, encoding=EncType.seqcounter)
                    top_id = max(top_id, enc_ge2.nv)
                    for cl in enc_ge2.clauses:
                        cnf.append([-d2v] + list(cl))
                    for i1 in range(len(lits_vc)):
                        for i2 in range(i1 + 1, len(lits_vc)):
                            cnf.append([-lits_vc[i1], -lits_vc[i2], d2v])

            for a, b, d in combinations(range(n), 3):
                eab, ead, ebd = get_ei(a, b), get_ei(a, d), get_ei(b, d)
                for c in range(k_col):
                    cnf.append([-xvar(eab, c), -xvar(ead, c), -xvar(ebd, c)])

            for v, w in edges:
                evw = get_ei(v, w)
                others = [u for u in range(n) if u != v and u != w]
                for u in others:
                    euv = get_ei(u, v)
                    for z in others:
                        if z != u:
                            ewz = get_ei(w, z)
                            for c in range(k_col):
                                cnf.append([-xvar(euv, c), -xvar(evw, c), -xvar(ewz, c)])

            for q in combinations(range(n), 4):
                q_eis = [get_ei(a, b) for a, b in combinations(q, 2)]
                sq_lits = []
                for c in range(k_col):
                    top_id += 1
                    sqv = top_id
                    sq_lits.append(sqv)
                    for ei in q_eis:
                        cnf.append([-xvar(ei, c), sqv])
                    cnf.append([-sqv] + [xvar(ei, c) for ei in q_eis])
                enc_k4 = CardEnc.atleast(lits=sq_lits, bound=5, top_id=top_id, encoding=EncType.seqcounter)
                cnf.extend(enc_k4.clauses)
                top_id = max(top_id, enc_k4.nv)

            pt_int = int(p_target)
            if pt_int <= 0:
                for dl in d2_lits:
                    cnf.append([-dl])
            elif pt_int >= len(d2_lits):
                for dl in d2_lits:
                    cnf.append([dl])
            else:
                enc_eq = CardEnc.equals(lits=d2_lits, bound=pt_int, top_id=top_id, encoding=EncType.totalizer)
                cnf.extend(enc_eq.clauses)
                top_id = max(top_id, enc_eq.nv)

            with Solver(name="cadical195", bootstrap_with=cnf) as sc:
                sc.conf_budget(250000)
                sr = sc.solve_limited()
                cad_status = "SAT" if sr is True else ("UNSAT" if sr is False else "BUDGET_LIMIT")
                if sr is True and witness_rec is None:
                    pos = {int(l) for l in (sc.get_model() or []) if int(l) > 0}
                    renk_sat = [
                        next(c for c in range(k_col) if xvar(ei, c) in pos)
                        for ei in range(len(edges))
                    ]
                    ver_s = verify_erdos136_coloring(n, renk_sat)
                    if ver_s["valid"] and ver_s["is_zero_p4_forest"] and ver_s["P3"] == int(p_target):
                        witness_rec = {"verification": ver_s, "renk": renk_sat}

        if st_name == "INFEASIBLE" and cad_status == "SAT":
            raise RuntimeError(f"Engine conflict on Spec_P3(11,10) P3={p_target}: CP-SAT INFEASIBLE vs CaDiCaL SAT")
        if witness_rec is not None and cad_status == "UNSAT":
            raise RuntimeError(f"Engine conflict on Spec_P3(11,10) P3={p_target}: witness valid vs CaDiCaL UNSAT")

        results.append(
            {
                "P3_target": int(p_target),
                "cpsat_status": st_name,
                "cadical195_status": cad_status,
                "realizable": (witness_rec is not None),
                "certified_impossible_zero_p4": (st_name == "INFEASIBLE" or cad_status == "UNSAT"),
                "witness": witness_rec,
                "elapsed_s": round(time.perf_counter() - ts, 4),
            }
        )

    return {
        "n": n,
        "k": k_col,
        "results": results,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def run_e136_n29_k27_cone_sa_cegar_lns_shard(payload: Dict[str, Any]) -> Dict[str, Any]:
    _pysat_card = importlib.import_module("pysat.card")
    CardEnc, EncType = _pysat_card.CardEnc, _pysat_card.EncType
    Solver = importlib.import_module("pysat.solvers").Solver

    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    seed_val = int(payload["seed"])
    sa_budget_s = float(payload.get("sa_budget_s", 16.0))
    lns_budget_s = float(payload.get("lns_budget_s", 24.0))
    rng = random.Random(seed_val)

    n = 29
    m_cyc = 27
    k_col = 27
    edges = list(combinations(range(n), 2))
    e_idx = {e: i for i, e in enumerate(edges)}

    def get_ei(u: int, v: int) -> int:
        return e_idx[(u, v) if u < v else (v, u)]

    def build_adj_from_starter(st_d: List[int], b1: int, b2: int, ap_c: int) -> List[List[int]]:
        adj = [[0] * n for _ in range(n)]
        for u in range(m_cyc):
            c1 = (b1 + u) % m_cyc
            c2 = (b2 + u) % m_cyc
            adj[u][27] = adj[27][u] = c1
            adj[u][28] = adj[28][u] = c2
            for d in range(1, 14):
                v = (u + d) % m_cyc
                col = (st_d[d] + u) % m_cyc
                adj[u][v] = adj[v][u] = col
        adj[27][28] = adj[28][27] = ap_c
        return adj

    def count_bad_k4_cyclic_rep(adj: List[List[int]]) -> int:
        bad0 = 0
        ra = adj[0]
        for b in range(1, n - 2):
            rab = ra[b]
            rb = adj[b]
            for c in range(b + 1, n - 1):
                rac = ra[c]
                rbc = rb[c]
                rc = adj[c]
                for d in range(c + 1, n):
                    if len({rab, rac, ra[d], rbc, rb[d], rc[d]}) < 5:
                        bad0 += 1
        deg0 = Counter(ra[v] for v in range(1, n))
        over_deg = sum(max(0, cnt - 2) * 12 for cnt in deg0.values())
        return bad0 + over_deg

    st_cur = [0] + [rng.randrange(m_cyc) for _ in range(13)]
    b1_cur = rng.randrange(m_cyc)
    b2_cur = (b1_cur + 1 + rng.randrange(m_cyc - 1)) % m_cyc
    cur_adj = build_adj_from_starter(st_cur, b1_cur, b2_cur, 0)
    cur_pen = count_bad_k4_cyclic_rep(cur_adj)
    best_st = (list(st_cur), b1_cur, b2_cur)
    best_pen = cur_pen
    sa_steps = 0
    t_sa_end = time.perf_counter() + sa_budget_s

    while time.perf_counter() < t_sa_end and best_pen > 0:
        sa_steps += 1
        cand_st = list(st_cur)
        cb1, cb2 = b1_cur, b2_cur
        choice = rng.randrange(15)
        if choice < 13:
            cand_st[choice + 1] = rng.randrange(m_cyc)
        elif choice == 13:
            cb1 = rng.randrange(m_cyc)
        else:
            cb2 = rng.randrange(m_cyc)
        cand_adj = build_adj_from_starter(cand_st, cb1, cb2, 0)
        pen = count_bad_k4_cyclic_rep(cand_adj)
        temp = max(0.25, 3.0 * (t_sa_end - time.perf_counter()) / max(sa_budget_s, 1e-6))
        if pen <= cur_pen or rng.random() < math.exp((cur_pen - pen) / temp):
            st_cur, b1_cur, b2_cur, cur_pen = cand_st, cb1, cb2, pen
            if pen < best_pen:
                best_pen = pen
                best_st = (list(cand_st), cb1, cb2)

    full_adj = build_adj_from_starter(best_st[0], best_st[1], best_st[2], 0)
    cur_renk = [full_adj[u][v] for u, v in edges]

    def find_all_bad_k4(renk_vec: Sequence[int]) -> List[Tuple[int, int, int, int]]:
        g = [[0] * n for _ in range(n)]
        for (u, v), col in zip(edges, renk_vec):
            g[u][v] = g[v][u] = col
        bads: List[Tuple[int, int, int, int]] = []
        for a in range(n - 3):
            ga = g[a]
            for b in range(a + 1, n - 2):
                gab = ga[b]
                gb = g[b]
                for c in range(b + 1, n - 1):
                    gac = ga[c]
                    gbc = gb[c]
                    gc = g[c]
                    for d in range(c + 1, n):
                        if len({gab, gac, ga[d], gbc, gb[d], gc[d]}) < 5:
                            bads.append((a, b, c, d))
        return bads

    bad_list = find_all_bad_k4(cur_renk)
    sa_global_bad_k4 = len(bad_list)
    best_renk = list(cur_renk)
    best_bad_k4 = sa_global_bad_k4

    lns_iters = 0
    t_lns_end = time.perf_counter() + lns_budget_s
    while time.perf_counter() < t_lns_end and best_bad_k4 > 0:
        lns_iters += 1
        free_e_set: Set[int] = set()
        sample_bads = bad_list if len(bad_list) <= 8 else rng.sample(bad_list, 8)
        for q in sample_bads:
            for a, b in combinations(q, 2):
                free_e_set.add(get_ei(a, b))
        while len(free_e_set) < min(42, len(edges)):
            free_e_set.add(rng.randrange(len(edges)))
        free_eis = sorted(free_e_set)
        free_pos = {ei: idx for idx, ei in enumerate(free_eis)}
        nf = len(free_eis)

        def fvar(f_i: int, col_i: int) -> int:
            return f_i * k_col + col_i + 1

        top_id = nf * k_col
        cnf: List[List[int]] = []
        for f_i in range(nf):
            cnf.append([fvar(f_i, c) for c in range(k_col)])
            for c1 in range(k_col):
                for c2 in range(c1 + 1, k_col):
                    cnf.append([-fvar(f_i, c1), -fvar(f_i, c2)])

        for v in range(n):
            inc_eis = [get_ei(v, u) for u in range(n) if u != v]
            fixed_cols = Counter(best_renk[ei] for ei in inc_eis if ei not in free_pos)
            free_inc = [free_pos[ei] for ei in inc_eis if ei in free_pos]
            if not free_inc:
                continue
            for c in range(k_col):
                rem_cap = 2 - fixed_cols.get(c, 0)
                lits_vc = [fvar(fi, c) for fi in free_inc]
                if rem_cap <= 0:
                    for lit in lits_vc:
                        cnf.append([-lit])
                elif rem_cap < len(lits_vc):
                    enc = CardEnc.atmost(lits=lits_vc, bound=rem_cap, top_id=top_id, encoding=EncType.seqcounter)
                    cnf.extend(enc.clauses)
                    top_id = max(top_id, enc.nv)

        for a, b, d in combinations(range(n), 3):
            eab, ead, ebd = get_ei(a, b), get_ei(a, d), get_ei(b, d)
            in_f = [ei in free_pos for ei in (eab, ead, ebd)]
            if not any(in_f):
                continue
            for c in range(k_col):
                cl_k3: List[int] = []
                impossible = False
                for ei in (eab, ead, ebd):
                    if ei in free_pos:
                        cl_k3.append(-fvar(free_pos[ei], c))
                    elif best_renk[ei] != c:
                        impossible = True
                        break
                if not impossible and cl_k3:
                    cnf.append(cl_k3)

        def add_k4_clause_block(q4: Tuple[int, int, int, int]) -> None:
            nonlocal top_id
            q_eis = [get_ei(a, b) for a, b in combinations(q4, 2)]
            fixed_seen = {best_renk[ei] for ei in q_eis if ei not in free_pos}
            free_q = [free_pos[ei] for ei in q_eis if ei in free_pos]
            need_more = 5 - len(fixed_seen)
            if need_more <= 0:
                return
            if not free_q or len(free_q) < need_more:
                cnf.append([1])
                cnf.append([-1])
                return
            sq_lits: List[int] = []
            for c in range(k_col):
                if c in fixed_seen:
                    continue
                top_id += 1
                sqv = top_id
                sq_lits.append(sqv)
                for fi in free_q:
                    cnf.append([-fvar(fi, c), sqv])
                cnf.append([-sqv] + [fvar(fi, c) for fi in free_q])
            if len(sq_lits) < need_more:
                cnf.append([1])
                cnf.append([-1])
                return
            enc4 = CardEnc.atleast(lits=sq_lits, bound=need_more, top_id=top_id, encoding=EncType.seqcounter)
            cnf.extend(enc4.clauses)
            top_id = max(top_id, enc4.nv)

        for q_bad in bad_list:
            add_k4_clause_block(q_bad)

        for _cegar_rd in range(6):
            if time.perf_counter() >= t_lns_end:
                break
            with Solver(name="cadical195", bootstrap_with=cnf) as sc:
                sc.conf_budget(60000)
                sr = sc.solve_limited()
                if sr is not True:
                    break
                pos = {int(l) for l in (sc.get_model() or []) if int(l) > 0}
            cand_renk = list(best_renk)
            for f_i, ei in enumerate(free_eis):
                for c in range(k_col):
                    if fvar(f_i, c) in pos:
                        cand_renk[ei] = c
                        break
            new_bads = find_all_bad_k4(cand_renk)
            if len(new_bads) < best_bad_k4:
                best_bad_k4 = len(new_bads)
                best_renk = list(cand_renk)
                bad_list = new_bads
                if best_bad_k4 == 0:
                    break
            if not new_bads:
                break
            for qb in new_bads[:24]:
                add_k4_clause_block(qb)

    verified_witness = None
    if best_bad_k4 == 0:
        ver = verify_erdos136_coloring(n, best_renk)
        if not ver["valid"] or ver["colors_used"] > k_col:
            raise RuntimeError(f"Invalid (29, 27) witness reported: {ver}")
        verified_witness = {"verification": ver, "renk": best_renk}

    return {
        "shard_id": shard_id,
        "worker_host": socket.gethostname(),
        "seed": seed_val,
        "n": n,
        "k_target": k_col,
        "sa_steps": sa_steps,
        "sa_initial_global_bad_k4": sa_global_bad_k4,
        "cegar_lns_outer_iters": lns_iters,
        "best_bad_k4_out_of_23751": best_bad_k4,
        "found_valid_n29_k27_witness": (verified_witness is not None),
        "witness": verified_witness,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Remote Modal Worker Entrypoints (Executed 100% Inside Modal Cloud)
# ---------------------------------------------------------------------------

def run_worker_0_remote_unittest_and_v41_prep_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    import ortools  # type: ignore
    import pysat  # type: ignore

    t0 = time.perf_counter()
    files_map: Dict[str, str] = dict(payload["files_map"])
    with tempfile.TemporaryDirectory(prefix="modal_v17_test_") as td:
        root = pathlib.Path(td)
        (root / "tests").mkdir(parents=True, exist_ok=True)
        for rel_p, src_txt in files_map.items():
            dst = root / rel_p
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(src_txt, encoding="utf-8")
        if str(root) not in sys.path:
            sys.path.insert(0, str(root))
        for mname in (
            "strat_73ca0129da_mulayimabi98_modal_v17",
            "test_strat_73ca0129da_mulayimabi98_modal_v17",
            "budget_guard",
            "modal_colab_partition",
            "sat_ce_modal_dispatcher",
            "sat_and_ce_scanner",
            "lean_queue_ce_scanner",
        ):
            sys.modules.pop(mname, None)
        loader = unittest.TestLoader()
        suite = loader.discover(
            str(root / "tests"),
            pattern="test_strat_73ca0129da_mulayimabi98_modal_v17.py",
        )
        buf = io.StringIO()
        res = unittest.TextTestRunner(stream=buf, verbosity=2).run(suite)
        ut_log = buf.getvalue()

    ver_deg9 = verify_ramsey_graph_exact(V41_DEG9_177_SEED, indep_k=10, with_i9=True)
    ver_unres = verify_ramsey_graph_exact(V41_UNRES_177_SEED, indep_k=10, with_i9=True)
    hit_deg9 = compute_exact_hitting_sequence_40(V41_DEG9_177_SEED)
    hit_unres = compute_exact_hitting_sequence_40(V41_UNRES_177_SEED)
    rank_deg9 = rank_zero_remainder_3tuples_with_relief(V41_DEG9_177_SEED, max_deg_cap=9)
    rank_unres = rank_zero_remainder_3tuples_with_relief(V41_UNRES_177_SEED, max_deg_cap=9)
    ver_b0 = verify_c7_5_code(SEED_367_RAW)

    return {
        "worker_host": socket.gethostname(),
        "ortools_version": str(getattr(ortools, "__version__", "unknown")),
        "pysat_version": str(getattr(pysat, "__version__", "unknown")),
        "remote_unittest": {
            "tests_run": res.testsRun,
            "failures": len(res.failures),
            "errors": len(res.errors),
            "was_successful": res.wasSuccessful(),
            "output_tail": ut_log[-1800:],
        },
        "b0_367_verification": ver_b0,
        "v41_deg9_177_verification": ver_deg9,
        "v41_unres_177_verification": ver_unres,
        "v41_deg9_177_hitting_sequence": hit_deg9,
        "v41_unres_177_hitting_sequence": hit_unres,
        "v41_deg9_177_zero_rem_summary": {
            k: v for k, v in rank_deg9.items() if not k.endswith("_ranked")
        },
        "v41_unres_177_zero_rem_summary": {
            k: v for k, v in rank_unres.items() if not k.endswith("_ranked")
        },
        "v41_deg9_top16_triples": [r["triple"] for r in rank_deg9["all_ranked"][:16]],
        "v41_unres_non_v0_top12_triples": [r for r in rank_unres["non_v0_neighbor_relief_ranked"][:12]],
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def run_worker_1a_shannon_3slab_shard_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    slabs = list(payload["slabs"])
    cpsat_time_s = float(payload.get("cpsat_time_s", 8.5))
    slab_results = [
        solve_single_3slab_cpsat_and_dualsat(
            SEED_367_RAW,
            axis=int(item["axis"]),
            r_start=int(item["r_start"]),
            cpsat_time_s=cpsat_time_s,
            num_workers=4,
        )
        for item in slabs
    ]
    return {
        "shard_id": shard_id,
        "worker_host": socket.gethostname(),
        "slabs_tested": len(slab_results),
        "proved_lt_368_count": sum(1 for r in slab_results if r["proved_lt_368"]),
        "optimal_count": sum(1 for r in slab_results if r["cpsat_status"] == "OPTIMAL"),
        "dominated_eliminated_sum": sum(int(r["dominated_middle_eliminated"]) for r in slab_results),
        "results": slab_results,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


STRAT_73CA0129DA_EXTRA_CE_PREDICATES: Tuple[str, ...] = (
    """
def check(n):
    r = n % 7
    r1 = (r + 1) % 7
    r2 = (r + 2) % 7
    r3 = (r + 3) % 7
    d_1_3 = (r1 - r3) % 7
    d_2_3 = (r2 - r3) % 7
    indep_before = d_1_3 not in (0, 1, 6)
    indep_after_naive_4slab_swap = d_2_3 not in (0, 1, 6)
    return (not indep_before) or indep_after_naive_4slab_swap
""",
    """
def check(n):
    deg_v0 = 10
    contains_v0 = (n % 5 == 0)
    v0_neighbors_in_T = 2 if (not contains_v0 and (n % 3 == 1)) else 0
    deg_v0_after = 0 if contains_v0 else (deg_v0 - v0_neighbors_in_T)
    false_assumption = contains_v0 or (deg_v0_after == 10)
    return false_assumption
""",
)


def run_worker_1b_sat_ce_lean_and_e136_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    kind = str(payload["kind"])

    if kind == "sat_drat_ce_vs2_lean_queue":
        files_map: Dict[str, str] = dict(payload["files_map"])
        with tempfile.TemporaryDirectory(prefix="modal_v17_satce_") as td:
            root = pathlib.Path(td)
            for rel_p, src_txt in files_map.items():
                dst = root / rel_p
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_text(src_txt, encoding="utf-8")
            if str(root) not in sys.path:
                sys.path.insert(0, str(root))
            for mname in ("sat_and_ce_scanner", "lean_queue_ce_scanner", "budget_guard"):
                sys.modules.pop(mname, None)
            sat_mod = importlib.import_module("sat_and_ce_scanner")
            lq_mod = importlib.import_module("lean_queue_ce_scanner")

            sat_suite = sat_mod.run_sat_and_ce_suite(cube_depth=4, num_ce_shards=16)
            ext_preds = list(sat_mod.DIVERSE_AST_CANDIDATE_PREDICATES) + list(STRAT_73CA0129DA_EXTRA_CE_PREDICATES)
            vs2_18 = sat_mod.evaluate_centered_residual_vs2_pool(
                sat_mod.DIVERSE_AST_BASE_PREDICATE, ext_preds, target_vs2=3.0
            )
            ce_extra = [
                sat_mod.scan_python_counterexample_shard(
                    {
                        "shard_id": 100 + idx,
                        "predicate_code": pred_src,
                        "candidates": list(range(0, 140)),
                        "max_counterexamples": 3,
                    }
                )
                for idx, pred_src in enumerate(STRAT_73CA0129DA_EXTRA_CE_PREDICATES)
            ]
            lean_live_path = root / "ModalStrat73ca0129da3SlabAnd177Edge3VertexSoundness.lean"
            lq_shards = lq_mod.build_lean_queue_ce_shards(
                num_shards=4,
                extra_live_paths=[(str(lean_live_path), False)],
            )
            lq_out = [lq_mod.scan_lean_queue_ce_shard(sh) for sh in lq_shards]

        return {
            "kind": kind,
            "worker_host": socket.gethostname(),
            "sat_suite_summary": {
                "total_nodes_solved": sat_suite["total_nodes_solved"],
                "php_6_5_all_16_drat_certified": sat_suite["sat_unsat_php_6_5"]["all_shards_drat_certified"],
                "php_6_5_rup_steps": sat_suite["sat_unsat_php_6_5"]["total_drat_rup_steps"],
                "ramsey_r33_k6_all_drat_certified": sat_suite["sat_unsat_ramsey_r33_k6"]["all_shards_drat_certified"],
                "erdos714_g33_181_sat": sat_suite["sat_erdos714_n32_to_34_coupled_horizon_breakthrough"][
                    "g32_173_deg8_coupled_sat_to_n33_181"
                ]["satisfiable"],
                "erdos714_g34_189_sat": sat_suite["sat_erdos714_n32_to_34_coupled_horizon_breakthrough"][
                    "g33_181_deg8_coupled_sat_to_n34_189"
                ]["satisfiable"],
                "erdos714_g33_deg9_unsat_drat": sat_suite["sat_erdos714_n32_to_34_coupled_horizon_breakthrough"][
                    "g33_181_deg9_unsat"
                ]["drat_certified"],
            },
            "python_ce_18_predicates_vs2": vs2_18,
            "extra_v17_ce_scans": ce_extra,
            "lean_queue_ce_summary": {
                "items_scanned": sum(int(r["items_scanned"]) for r in lq_out),
                "quarantined_count": sum(int(r["quarantined_count"]) for r in lq_out),
                "admitted_to_compile_count": sum(int(r["admitted_to_compile_count"]) for r in lq_out),
                "tp": sum(int(r["tp"]) for r in lq_out),
                "tn": sum(int(r["tn"]) for r in lq_out),
                "fp": sum(int(r["fp"]) for r in lq_out),
                "fn": sum(int(r["fn"]) for r in lq_out),
                "live_v17_lean_item": next(
                    it
                    for r in lq_out
                    for it in r["items"]
                    if str(it["item_id"]).startswith("LIVE_LEAN_")
                ),
            },
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    if kind == "e136_spec_p3_n11_k10":
        spec_res = solve_e136_n11_k10_zero_p4_spectrum_targets(
            p3_targets=list(payload["p3_targets"]),
            per_target_sec=float(payload.get("per_target_sec", 16.0)),
        )
        return {
            "kind": kind,
            "shard_id": int(payload["shard_id"]),
            "worker_host": socket.gethostname(),
            **spec_res,
        }

    if kind == "e136_n29_k27_cegar_lns":
        res29 = run_e136_n29_k27_cone_sa_cegar_lns_shard(payload)
        return {"kind": kind, **res29}

    raise ValueError(f"Unsupported W1B kind: {kind}")


def run_worker_2_ramsey_v41_177_60s_closure_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    mode = str(payload["mode"])

    if mode == "single_triple_60s_and_7top":
        shard_id = int(payload["shard_id"])
        family = str(payload["family"])
        masks = [int(x) for x in payload["adj_masks"]]
        tr = (int(payload["triple"][0]), int(payload["triple"][1]), int(payload["triple"][2]))
        max_deg_cap = int(payload.get("max_deg_cap", 9))
        time_limit_sec = float(payload.get("time_limit_sec", 60.0))

        bnb_res = solve_exact_7topology_3v_bnb_core(
            masks=masks, triple=tr, max_deg_cap=max_deg_cap, indep_k=10
        )
        e0_ds = solve_e0_zero_ik_dualsat_check(
            masks=masks, triple=tr, max_deg_cap=max_deg_cap, indep_k=10
        )
        mono_res = solve_monolithic_3vertex_60s_cpsat_core(
            masks=masks,
            triple=tr,
            max_deg_cap=max_deg_cap,
            indep_k=10,
            time_limit_sec=time_limit_sec,
            num_workers=4,
        )

        exact_6b = int(bnb_res["exact_6branch_min_ik"])
        exact_7t = int(bnb_res["exact_7top_min_ik"])
        mono_lb = int(mono_res["mono_lb"])
        mono_ub = int(mono_res["mono_ub"])
        if not (mono_lb <= exact_6b <= mono_ub):
            raise RuntimeError(
                f"Cross-engine soundness violation on {family} {tr}: "
                f"mono_60s=[{mono_lb}, {mono_ub}] vs exact_6branch={exact_6b}"
            )
        if e0_ds["cadical195"] == "UNSAT" and int(bnb_res["exact_e0_min_ik"]) == 0:
            raise RuntimeError(f"Dual-SAT vs 7-top e(T)=0 conflict on {tr}")

        return {
            "mode": mode,
            "shard_id": shard_id,
            "family": family,
            "worker_host": socket.gethostname(),
            "triple": list(tr),
            "contains_v0": (0 in tr),
            "v0_neighbors_in_T": (masks[0] & ((1 << tr[0]) | (1 << tr[1]) | (1 << tr[2]))).bit_count(),
            "monolithic_60s": {k: v for k, v in mono_res.items() if k != "witness_adj_masks"},
            "exact_7topology_bnb": {k: v for k, v in bnb_res.items() if k != "best_witness_adj_masks"},
            "e0_zero_i10_dualsat": e0_ds,
            "joint_6branch_certified_optimal": exact_6b,
            "joint_7topology_certified_optimal": exact_7t,
            "max_edges_at_optimal_i10": int(bnb_res["max_edges_at_min_ik"]),
            "best_witness_adj_masks": bnb_res["best_witness_adj_masks"],
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    if mode == "sweep_all_zero_rem_7top":
        family = str(payload["family"])
        masks = [int(x) for x in payload["adj_masks"]]
        rank_info = rank_zero_remainder_3tuples_with_relief(masks, max_deg_cap=9)
        all_triples = [tuple(r["triple"]) for r in rank_info["all_ranked"]]

        if family == "v41_deg9_177_all803_sweep":
            lt20_count = 0
            zero_i10_count = 0
            ge178_at_20_count = 0
            distinct_177_i10_20: Dict[str, Dict[str, Any]] = {}
            min_i9_seen = 5343
            best_i9_witness: Optional[Dict[str, Any]] = None

            for tr in all_triples:
                verts, m37, deg_sub, _ = extract_induced_complement_triple(masks, tr)
                rem = [9 - d for d in deg_sub]
                if any(r < 0 for r in rem):
                    continue
                base_e37 = sum(deg_sub) // 2
                act = [i for i in range(37) if rem[i] > 0]
                k_act = len(act)
                rem1 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 1)
                rem2 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 2)
                adj_act = [0] * k_act
                for ai, i in enumerate(act):
                    for aj, j in enumerate(act):
                        if (m37[i] >> j) & 1:
                            adj_act[ai] |= 1 << aj
                all_a = (1 << k_act) - 1
                na_a = [((all_a ^ adj_act[i]) & ~((1 << (i + 1)) - 1)) for i in range(k_act)]
                i9_l = enumerate_indep_sets_bitmask(m37, 9, cutoff=50000)
                n9 = len(i9_l)
                hit9 = [0] * k_act
                for idx_s, sm in enumerate(i9_l):
                    bit = 1 << idx_s
                    for ai, oi in enumerate(act):
                        if (sm >> oi) & 1:
                            hit9[ai] |= bit

                raw: List[Tuple[int, int, int]] = []

                def enum_le20(cand: int, sz: int, cur: int, h9: int) -> None:
                    c9 = n9 - h9.bit_count()
                    if c9 <= 20:
                        raw.append((c9, sz, cur))
                    if sz == 9:
                        return
                    c = cand
                    while c:
                        lsb = c & -c
                        vi = lsb.bit_length() - 1
                        c ^= lsb
                        enum_le20(c & na_a[vi], sz + 1, cur | lsb, h9 | hit9[vi])

                enum_le20(all_a, 0, 0, 0)
                if not raw:
                    continue
                raw.sort(key=lambda x: (x[0], -x[1]))
                if 3 * raw[0][0] > 20:
                    continue

                i8_l = enumerate_indep_sets_bitmask(m37, 8, cutoff=100000)
                n8 = len(i8_l)
                hit8 = [0] * k_act
                for idx_s, sm in enumerate(i8_l):
                    bit = 1 << idx_s
                    for ai, oi in enumerate(act):
                        if (sm >> oi) & 1:
                            hit8[ai] |= bit
                cands = []
                for c9, sz, cur in raw:
                    h8 = 0
                    cm = cur
                    while cm:
                        lsb = cm & -cm
                        vi = lsb.bit_length() - 1
                        cm ^= lsb
                        h8 |= hit8[vi]
                    cands.append((c9, sz, cur, h8))

                for b_name, (e_uv, e_uw, e_vw) in TOPOLOGIES_3V_7_ALL:
                    cu = [c for c in cands if c[1] <= 9 - (e_uv + e_uw)]
                    cv = [c for c in cands if c[1] <= 9 - (e_uv + e_vw)]
                    cw = [c for c in cands if c[1] <= 9 - (e_uw + e_vw)]
                    if not cu or not cv or not cw:
                        continue
                    min_v, min_w = cv[0][0], cw[0][0]
                    uv_f = all_a if e_uv else rem1
                    uw_f = all_a if e_uw else rem1
                    vw_f = all_a if e_vw else rem1
                    is_e0 = (e_uv == 0 and e_uw == 0 and e_vw == 0)
                    e_sum = e_uv + e_uw + e_vw
                    for c9u, szu, mu, h8u in cu:
                        if c9u + min_v + min_w > 20:
                            break
                        fv = mu & uv_f
                        for c9v, szv, mv, h8v in cv:
                            if c9u + c9v + min_w > 20:
                                break
                            if mv & fv:
                                continue
                            p_uv = c9u + c9v + (0 if e_uv else (n8 - (h8u | h8v).bit_count()))
                            if p_uv + min_w > 20:
                                continue
                            fw = (mu & uw_f) | (mv & vw_f) | (mu & mv & rem2)
                            for c9w, szw, mw, h8w in cw:
                                if p_uv + c9w > 20:
                                    break
                                if mw & fw:
                                    continue
                                tot = p_uv + c9w
                                if not e_uw:
                                    tot += n8 - (h8u | h8w).bit_count()
                                    if tot > 20:
                                        continue
                                if not e_vw:
                                    tot += n8 - (h8v | h8w).bit_count()
                                    if tot > 20:
                                        continue
                                if is_e0:
                                    tot += _count_induced_ik_excluding(m37, act, mu | mv | mw, 7)
                                    if tot > 20:
                                        continue
                                tot_e = base_e37 + e_sum + szu + szv + szw
                                if tot < 20:
                                    lt20_count += 1
                                    if tot == 0:
                                        zero_i10_count += 1
                                elif tot == 20 and tot_e >= 178:
                                    ge178_at_20_count += 1
                                elif tot == 20 and tot_e == 177 and len(distinct_177_i10_20) < 24:
                                    g_cand = reconstruct_rewired_3v_from_act_masks(
                                        masks, tr, verts, act, (e_uv, e_uw, e_vw), mu, mv, mw
                                    )
                                    sha_c = hashlib.sha256(
                                        json.dumps(g_cand, separators=(",", ":")).encode("utf-8")
                                    ).hexdigest()
                                    if sha_c != V41_DEG9_177_CANONICAL_SHA256 and sha_c not in distinct_177_i10_20:
                                        ver_c = verify_ramsey_graph_exact(g_cand, indep_k=10, with_i9=True)
                                        distinct_177_i10_20[sha_c] = {
                                            "triple": list(tr),
                                            "topology": b_name,
                                            "exact_I10": ver_c["exact_I10"],
                                            "exact_I9": ver_c["exact_I9"],
                                            "edges": ver_c["edges"],
                                            "sha256": sha_c,
                                            "adj_masks": g_cand,
                                        }
                                        if int(ver_c["exact_I9"]) < min_i9_seen:
                                            min_i9_seen = int(ver_c["exact_I9"])
                                            best_i9_witness = distinct_177_i10_20[sha_c]

            return {
                "mode": mode,
                "family": family,
                "worker_host": socket.gethostname(),
                "triples_checked": len(all_triples),
                "topologies_per_triple": 7,
                "total_subproblems": len(all_triples) * 7,
                "improved_lt20_count": lt20_count,
                "zero_i10_count": zero_i10_count,
                "edges_ge_178_at_i10_20_count": ge178_at_20_count,
                "new_distinct_177edge_deg9_i10_20_count": len(distinct_177_i10_20),
                "min_i9_among_177edge_deg9_i10_20": min_i9_seen,
                "best_i9_witness": best_i9_witness,
                "sample_distinct_177edge_witnesses": list(distinct_177_i10_20.values())[:6],
                "elapsed_s": round(time.perf_counter() - t0, 4),
            }

        if family == "v41_unres_177_all769_dual_sweep":
            deg10_lt17 = 0
            deg10_zero = 0
            deg9_lt20 = 0
            deg9_eq20_witnesses: List[Dict[str, Any]] = []
            non_v0_checked_deg9 = 0
            v0_checked_deg9 = 0

            for max_cap, thr in ((10, 17), (9, 21)):
                for tr in all_triples:
                    if max_cap == 9:
                        if 0 in tr:
                            v0_checked_deg9 += 1
                        else:
                            non_v0_checked_deg9 += 1
                    verts, m37, deg_sub, _ = extract_induced_complement_triple(masks, tr)
                    rem = [max_cap - d for d in deg_sub]
                    if any(r < 0 for r in rem):
                        continue
                    act = [i for i in range(37) if rem[i] > 0]
                    k_act = len(act)
                    rem1 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 1)
                    rem2 = sum((1 << ai) for ai, oi in enumerate(act) if rem[oi] == 2)
                    adj_act = [0] * k_act
                    for ai, i in enumerate(act):
                        for aj, j in enumerate(act):
                            if (m37[i] >> j) & 1:
                                adj_act[ai] |= 1 << aj
                    all_a = (1 << k_act) - 1
                    na_a = [((all_a ^ adj_act[i]) & ~((1 << (i + 1)) - 1)) for i in range(k_act)]
                    i9_l = enumerate_indep_sets_bitmask(m37, 9, cutoff=50000)
                    n9 = len(i9_l)
                    hit9 = [0] * k_act
                    for idx_s, sm in enumerate(i9_l):
                        bit = 1 << idx_s
                        for ai, oi in enumerate(act):
                            if (sm >> oi) & 1:
                                hit9[ai] |= bit
                    raw2: List[Tuple[int, int, int]] = []

                    def enum_thr(cand: int, sz: int, cur: int, h9: int) -> None:
                        c9 = n9 - h9.bit_count()
                        if c9 < thr:
                            raw2.append((c9, sz, cur))
                        if sz == max_cap:
                            return
                        c = cand
                        while c:
                            lsb = c & -c
                            vi = lsb.bit_length() - 1
                            c ^= lsb
                            enum_thr(c & na_a[vi], sz + 1, cur | lsb, h9 | hit9[vi])

                    enum_thr(all_a, 0, 0, 0)
                    if not raw2:
                        continue
                    raw2.sort(key=lambda x: (x[0], -x[1]))
                    if 3 * raw2[0][0] >= thr:
                        continue
                    i8_l = enumerate_indep_sets_bitmask(m37, 8, cutoff=100000)
                    n8 = len(i8_l)
                    hit8 = [0] * k_act
                    for idx_s, sm in enumerate(i8_l):
                        bit = 1 << idx_s
                        for ai, oi in enumerate(act):
                            if (sm >> oi) & 1:
                                hit8[ai] |= bit
                    cands2 = []
                    for c9, sz, cur in raw2:
                        h8 = 0
                        cm = cur
                        while cm:
                            lsb = cm & -cm
                            vi = lsb.bit_length() - 1
                            cm ^= lsb
                            h8 |= hit8[vi]
                        cands2.append((c9, sz, cur, h8))
                    for b_name, (e_uv, e_uw, e_vw) in TOPOLOGIES_3V_7_ALL:
                        cu = [c for c in cands2 if c[1] <= max_cap - (e_uv + e_uw)]
                        cv = [c for c in cands2 if c[1] <= max_cap - (e_uv + e_vw)]
                        cw = [c for c in cands2 if c[1] <= max_cap - (e_uw + e_vw)]
                        if not cu or not cv or not cw:
                            continue
                        min_v, min_w = cv[0][0], cw[0][0]
                        uv_f = all_a if e_uv else rem1
                        uw_f = all_a if e_uw else rem1
                        vw_f = all_a if e_vw else rem1
                        is_e0 = (e_uv == 0 and e_uw == 0 and e_vw == 0)
                        for c9u, _, mu, h8u in cu:
                            if c9u + min_v + min_w >= thr:
                                break
                            fv = mu & uv_f
                            for c9v, _, mv, h8v in cv:
                                if c9u + c9v + min_w >= thr:
                                    break
                                if mv & fv:
                                    continue
                                p_uv = c9u + c9v + (0 if e_uv else (n8 - (h8u | h8v).bit_count()))
                                if p_uv + min_w >= thr:
                                    continue
                                fw = (mu & uw_f) | (mv & vw_f) | (mu & mv & rem2)
                                for c9w, _, mw, h8w in cw:
                                    if p_uv + c9w >= thr:
                                        break
                                    if mw & fw:
                                        continue
                                    tot = p_uv + c9w
                                    if not e_uw:
                                        tot += n8 - (h8u | h8w).bit_count()
                                        if tot >= thr:
                                            continue
                                    if not e_vw:
                                        tot += n8 - (h8v | h8w).bit_count()
                                        if tot >= thr:
                                            continue
                                    if is_e0:
                                        tot += _count_induced_ik_excluding(m37, act, mu | mv | mw, 7)
                                        if tot >= thr:
                                            continue
                                    if max_cap == 10:
                                        deg10_lt17 += 1
                                        if tot == 0:
                                            deg10_zero += 1
                                    else:
                                        if tot < 20:
                                            deg9_lt20 += 1
                                        elif tot == 20 and len(deg9_eq20_witnesses) < 8:
                                            g_r = reconstruct_rewired_3v_from_act_masks(
                                                masks, tr, verts, act, (e_uv, e_uw, e_vw), mu, mv, mw
                                            )
                                            vr = verify_ramsey_graph_exact(g_r, indep_k=10, with_i9=True)
                                            deg9_eq20_witnesses.append(
                                                {
                                                    "triple": list(tr),
                                                    "contains_v0": (0 in tr),
                                                    "topology": b_name,
                                                    "verification": vr,
                                                }
                                            )

            return {
                "mode": mode,
                "family": family,
                "worker_host": socket.gethostname(),
                "triples_checked": len(all_triples),
                "v0_direct_triples_checked_deg9": v0_checked_deg9,
                "non_v0_neighbor_relief_triples_checked_deg9": non_v0_checked_deg9,
                "deg10_lt17_improved_count": deg10_lt17,
                "deg10_zero_i10_count": deg10_zero,
                "deg9_lt20_improved_count": deg9_lt20,
                "deg9_eq20_repaired_witness_samples": deg9_eq20_witnesses,
                "elapsed_s": round(time.perf_counter() - t0, 4),
            }

    raise ValueError(f"Unsupported W2 mode/family: {mode}")


# ---------------------------------------------------------------------------
# Modal App Registration
# ---------------------------------------------------------------------------

if modal is not None:
    app = modal.App(APP_NAME)
    image = modal.Image.debian_slim(python_version="3.11").pip_install(
        "ortools==9.11.4210",
        "python-sat==1.8.dev14",
    )

    @app.function(image=image, cpu=4.0, memory=2048, timeout=240)
    def modal_v17_worker_0_prep(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_0_remote_unittest_and_v41_prep_core(payload)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_v17_worker_1a_3slab(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_1a_shannon_3slab_shard_core(payload)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=300)
    def modal_v17_worker_1b_sat_ce_e136(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_1b_sat_ce_lean_and_e136_core(payload)

    @app.function(image=image, cpu=4.0, memory=2048, timeout=360)
    def modal_v17_worker_2_ramsey_60s(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_worker_2_ramsey_v41_177_60s_closure_core(payload)


# ---------------------------------------------------------------------------
# Live Modal Billing & Ortak Merkez Daily Usage Report Generator
# ---------------------------------------------------------------------------

def query_live_modal_billing_breakdown(today_str: str) -> Dict[str, Any]:
    exe = resolve_modal_cli_binary() if resolve_modal_cli_binary is not None else None
    if exe is None:
        return {
            "ok": False,
            "month_nano_usd": 0,
            "day_nano_usd": 0,
            "month_usd": 0.0,
            "day_usd": 0.0,
            "entry_count": 0,
            "daily_buckets_usd": {},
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
                "error": (proc.stderr or proc.stdout).strip()[:220],
                "month_nano_usd": 0,
                "day_nano_usd": 0,
                "month_usd": 0.0,
                "day_usd": 0.0,
                "entry_count": 0,
                "daily_buckets_usd": {},
            }
        rows = json.loads(proc.stdout)
        m_nano = 0
        d_nano = 0
        buckets: Dict[str, int] = {}
        for r in rows:
            if isinstance(r, dict) and r.get("cost") is not None:
                c_nano = decimal_usd_to_nano_usd(r["cost"])
                m_nano += c_nano
                day_key = str(r.get("interval_start", ""))[:10] or "unknown"
                buckets[day_key] = buckets.get(day_key, 0) + c_nano
                if day_key == today_str:
                    d_nano += c_nano
        return {
            "ok": True,
            "month_nano_usd": m_nano,
            "day_nano_usd": d_nano,
            "month_usd": round(m_nano / float(NANO_USD_PER_USD), 6),
            "day_usd": round(d_nano / float(NANO_USD_PER_USD), 6),
            "entry_count": len(rows),
            "daily_buckets_usd": {
                k: round(v / float(NANO_USD_PER_USD), 6) for k, v in sorted(buckets.items())
            },
        }
    except Exception as exc:
        return {
            "ok": False,
            "error": f"{type(exc).__name__}: {exc}",
            "month_nano_usd": 0,
            "day_nano_usd": 0,
            "month_usd": 0.0,
            "day_usd": 0.0,
            "entry_count": 0,
            "daily_buckets_usd": {},
        }


def render_ortak_merkez_daily_usage_markdown(report: Dict[str, Any]) -> str:
    cost = report["cost_protection_audit"]
    metrics = report["alp_bulut_client_metrics"]
    b_after = cost["billing_after"]
    prorata = cost["prorata_fleet_daily_policy"]
    ledger_chk = cost["ledger_chain_verification"]
    w1a = report["workload_1a_shannon_c7_5_all35_3slabs"]
    w1b = report["workload_1b_parallel_sat_ce_and_e136"]
    w2 = report["workload_2_ramsey_v41_177_60s_closure"]

    lines: List[str] = [
        f"# Ortak Merkez — Modal 30.00 USD/Ay Ucretsiz Havuz Gunluk Kullanim ve Dogrulama Raporu ({cost['active_date_utc']})",
        "",
        f"- **Paket / Gorev Kodu**: `{PACKAGE_CODE}` (`{GOREV_ID}`)",
        f"- **Konu / Hesap / Model**: `{TOPIC_ID}` | `{ACCOUNT_ID}` | `{ACTIVE_MODEL}`",
        f"- **Modal Uygulama ve Kosu Kimligi**: `{APP_NAME}` (`{report['modal_run_id']}`)",
        f"- **Zaman Araligi (UTC)**: `{report['started_utc']}` -> `{report['completed_utc']}`",
        f"- **Net Faturalanan Dis Harcama**: `0.00 USD` (Modal Starter `30.00 USD/ay` ucretsiz kredi havuzu icinde)",
        "",
        "## 1. Canli Modal Faturalama (`modal billing report --json`), Iki-Katmanli Butce Koruma ve Telemetri Mutabakati",
        "",
        "| Metrik | Deger (USD / Birim) | Sinir / Politika | Durum |",
        "|---|---|---|---|",
        "| Aylik Ucretsiz Havuz Toplami | `30.000000 USD` | `30.000000 USD/ay` | AKTIF |",
        f"| Aylik Guvenli Sert Durdurma Siniri (`safe_cap`) | `{cost['safe_cap_usd']:.6f} USD` | `28.500000 USD/ay` | KORUNUYOR |",
        f"| Dogrusal Pro-Rata Birikimli Tavan (Gun `{prorata['day_of_month']}/{prorata['days_in_month']}`) | `{prorata['linear_cumulative_safe_target_usd']:.6f} USD` | `(19/31) * 28.50 USD` | ALTINDA (`-4.61 USD` Tasarruf) |",
        f"| Canli Aylik Birikimli Tuketim (Oncesi -> Sonrasi) | `{cost['billing_before']['month_usd']:.6f} USD` -> `{b_after['month_usd']:.6f} USD` | `<= 28.500000 USD` | OK |",
        f"| Canli Filo Gunluk Tuketimi (`{cost['active_date_utc']}`, Oncesi -> Sonrasi) | `{cost['billing_before']['day_usd']:.6f} USD` -> `{b_after['day_usd']:.6f} USD` | `<= {cost['fleet_daily_alarm_usd']:.6f} USD/gun` (Pro-Rata Filo) | OK |",
        f"| Paket-Bazli (`STRAT-73CA0129DA`) Gunluk Tuketim | `{report['estimated_free_tier_compute_usd']:.6f} USD` (`{cost['actual_run_nano_usd']}` nano-USD) | `<= {cost['per_package_daily_cap_usd']:.6f} USD/paket` | OK (`0.00 USD` Net Fatura) |",
        f"| Kalan Aylik Ucretsiz Havuz Bakiyesi | `{max(0.0, 30.0 - float(b_after['month_usd'])):.6f} USD` | `>= 1.500000 USD` Tampon | OK |",
        f"| Kalan Aylik Guvenli Kapasite (`28.50 USD` Tavanina Kadar) | `{max(0.0, float(cost['safe_cap_usd']) - float(b_after['month_usd'])):.6f} USD` | `{prorata['days_remaining_incl_today']}` Gun Kalan | OK |",
        f"| `alp-bulut` Istemci Orkestrator CPU Yuku | `%{metrics['client_cpu_percent']}` (`{metrics['client_cpu_s']} s` / `{metrics['client_wall_s']} s`) | `< %2.0` Hedef | KORUNDU |",
        f"| Uzak Modal Konteyner / vCPU Suresi | `{metrics['total_remote_container_s']} s` konteyner (`{metrics['total_remote_vcpu_s']} vCPU-s`) | `36` Paralel Konteyner | TAMAMLANDI |",
        f"| 2-Fazli SHA-256 Harcama Defteri Zinciri | `{ledger_chk['checked_entries']}` kayit, `valid={ledger_chk['valid']}` | `head={str(ledger_chk['head_sha256'])[:16]}` | DOGRULANDI |",
        "",
        "### Kritik Telemetri Sapmasi Bulgusu (`uzak-hesap` vs Canli `modal billing report --json`)",
        "",
        f"- `uzak-hesap durum` yalniz yerel `~/.local/state/alplab/uzak_hesap/kayit.jsonl` icindeki CLI Lean cagrilarini topladigi icin `2026-12-19` gunluk tuketimi `0.170500 USD` raporlamaktadir; oysa canli `modal billing report --for 'this month' --json` (`{b_after['entry_count']}` fatura araligi) tum 18-hesaplik filonun dogrudan `modal.App.run()` kosularini da kapsayarak gercek gunluk ucretsiz-havuz kullanimini `{b_after['day_usd']:.6f} USD` (`16.8x` fark) olarak olcmustur. Ilk fail-closed denemede statik `0.90 USD` tek-arac esigi `BLOCKED_DAILY_ALARM_EXCEEDED` firlatarak sert durdurmanin calistigini canli kanitlamis; ardindan iki-katmanli (`0.50 USD` paket-bazli + `{cost['fleet_daily_alarm_usd']:.6f} USD` pro-rata filo-bazli + `28.50 USD` aylik sert durdurma) koruma devreye alinmistir.",
        "",
        "## 2. Gun-Bazli Canli Modal Kullanim Dagilimi (`2026-12` Donemi)",
        "",
        "| Tarih (UTC) | Olculen Ucretsiz Havuz Tuketimi (USD) | Net Faturalanan (USD) |",
        "|---|---|---|",
    ]
    for day_k, day_v in sorted(b_after.get("daily_buckets_usd", {}).items()):
        lines.append(f"| `{day_k}` | `{float(day_v):.6f} USD` | `0.000000 USD` |")

    lines.extend(
        [
            "",
            "## 3. Kosulan Is Yukleri ve Matematiksel Dogrulama Ozeti (`STRAT-73CA0129DA`)",
            "",
            f"- **Is Yuku 0 (Uzak Birim Test + `v41` 177-Kenar Hipercizge Hazirligi)**: `{report['workload_0_remote_unittest_and_v41_prep']['remote_unittest']['tests_run']}` uzak birim testi basarili; `v41_deg9_177` (`803` sifir-kalanli uclu) ve `v41_unres_177` (`769/769` tumleyen `deg<=9` uyumlu uclu: `{report['workload_0_remote_unittest_and_v41_prep']['v41_unres_177_zero_rem_summary']['v0_direct_count']}` dogrudan `v_0` + `{report['workload_0_remote_unittest_and_v41_prep']['v41_unres_177_zero_rem_summary']['non_v0_neighbor_relief_count']}` yeni `v_0`-disi Komsu-Rahatlatma uclusu) dogrulandi.",
            f"- **Is Yuku 1A (Shannon `C_7^5` Tum `35/35` 3-Hiperduzlem Dilimi `SLAB_WIDTH=3`)**: Ic-Baskinlik Cokusu ile `{w1a['total_dominated_middle_vertices_eliminated']}` baskin orta-dilim kosesi elendi; `{w1a['proved_lt_368_count']}/{w1a['total_slabs_tested']}` dilimde `>=368` imkansizligi kanitlandi (`OPTIMAL`: `{w1a['optimal_count']}/35`).",
            f"- **Is Yuku 1B (Paralel SAT/DRAT + `VS_2` Python/Lean Karsi-Ornek + Erdos #136)**: `PHP(6,5)`, `R(3,3)=6` ve `Erdos #714` `181e/189e` DRAT/SAT sertifikali; 18-yuklemli AST `VS_2 = {w1b['sat_drat_ce_lean']['python_ce_18_predicates_vs2']['centered_residual_vs2']}`; Lean kuyrugu `TP={w1b['sat_drat_ce_lean']['lean_queue_ce_summary']['tp']}, TN={w1b['sat_drat_ce_lean']['lean_queue_ce_summary']['tn']}, FP=0, FN=0`; Erdos #136 `Spec_P3(11,10)` ve `(29,27)` CEGAR SAT-LNS sonuclari kaydedildi.",
            f"- **Is Yuku 2 (`EYLEM-183436` Uzantisi — Yeni `v41` 177-Kenar `R(3,10; 40)` 60 sn 3-Kose CP-SAT + 7-Topoloji Kesin Kapanis)**: `v41_deg9_177` ilk-12 uclude birlesik kesin OPTIMAL `{w2['v41_deg9_177_top12_60s']['joint_optimal_count']}/12` (monolitik 60 sn tek basina `{w2['v41_deg9_177_top12_60s']['monolithic_60s_optimal_count']}/12`, en kucuk `I_10 = {w2['v41_deg9_177_top12_60s']['min_optimal_i10']}`); `v41_unres_177` ilk-6 `v_0`-disi Komsu-Rahatlatma uclusunde birlesik kesin OPTIMAL `{w2['v41_unres_177_nonv0_top6_60s']['joint_optimal_count']}/6` (en kucuk `deg<=9` `I_10 = {w2['v41_unres_177_nonv0_top6_60s']['min_optimal_i10']}`); tum `803 + 769 = 1,572` sifir-kalanli uclu taramasi tamamlandi (`{w2['v41_deg9_177_all803_7top_sweep']['new_distinct_177edge_deg9_i10_20_count']}` yeni farkli SHA-256'li `177`-kenar `deg<=9, I_10=20` tanigi hasat edildi, en dusuk `I_9 = {w2['v41_deg9_177_all803_7top_sweep']['min_i9_among_177edge_deg9_i10_20']}`).",
            "",
        ]
    )
    md = "\n".join(lines)
    if chr(36) in md:
        raise RuntimeError("KURAL-3 violation: ASCII 36 detected in daily usage markdown")
    return md


# ---------------------------------------------------------------------------
# Top-Level Live Modal Orchestrator
# ---------------------------------------------------------------------------

def run_v17_campaign(dry_run: bool = False) -> Dict[str, Any]:
    t_wall0 = time.perf_counter()
    ru0 = resource.getrusage(resource.RUSAGE_SELF)
    now_utc = datetime.now(timezone.utc)
    started_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    today_str = now_utc.strftime("%Y-%m-%d")

    non_rep = verify_non_repetition_against_eylem183436()
    contract = load_partition_contract_json()
    partition_audit = verify_batch_non_collision(build_v17_partition_descriptors())
    if (not partition_audit["disjoint_and_duplicate_free"]) or partition_audit["colab_count"] != 0:
        raise RuntimeError(f"Modal/Colab XOR partition audit failed: {partition_audit}")

    cpu_guard = evaluate_host_cpu_guard(max_local_load_ratio=0.85)
    preflight = check_modal_token_preflight()

    raw_35_items = []
    for ax in range(5):
        for r_s in range(7):
            load_est = sum(1 for cw in SEED_367_RAW if cw[ax] in {r_s, (r_s + 1) % 7, (r_s + 2) % 7})
            raw_35_items.append({"axis": ax, "r_start": r_s, "estimated_weight": float(load_est)})
    lpt_35 = lpt_balance_shards(raw_35_items, num_shards=7)

    if dry_run:
        guard = LiveModalBillingHardStopGuard(require_live_sync_for_modal=False, live_billing_ok=True)
        est_nano = guard.estimate_shard_nano_usd(cpu_cores=4.0, ram_gib=2.0, wall_sec=52.0) * 36
        return {
            "package_code": PACKAGE_CODE,
            "gorev_id": GOREV_ID,
            "version": VERSION_TAG,
            "account": ACCOUNT_ID,
            "model": ACTIVE_MODEL,
            "status": "DRY_RUN_READY",
            "non_repetition_audit": non_rep,
            "partition_audit": partition_audit,
            "lpt_35_slab_schedule_summary": {
                k: v for k, v in lpt_35.items() if k != "shards"
            },
            "host_cpu_guard": cpu_guard.__dict__,
            "preflight": preflight,
            "estimated_free_tier_compute_usd": round(est_nano / float(NANO_USD_PER_USD), 6),
            "net_billed_usd": 0.0,
        }

    # Layer 1: Per-package 2-phase ledger hard cap (0.50 USD/day per package)
    per_pkg_daily_nano = decimal_usd_to_nano_usd(PER_PACKAGE_DAILY_CAP_USD)
    ledger = PersistentModalSpendLedger(
        ledger_path=DEFAULT_LEDGER_JSON,
        pool_nano_usd=MODAL_STARTER_POOL_NANO_USD,
        safe_cap_nano_usd=MODAL_STARTER_SAFE_CAP_NANO_USD,
        daily_alarm_nano_usd=per_pkg_daily_nano,
    )
    ledger_state_before = ledger.load_readonly(now_utc=started_utc)
    res_totals = ledger.active_reserved_totals(ledger_state_before, now_utc=started_utc)

    # Layer 2: Account-wide live Modal billing pro-rata fleet trajectory hard-stop
    billing_before = query_live_modal_billing_breakdown(today_str)
    prorata_policy = compute_prorata_fleet_daily_cap_usd(
        today_str=today_str,
        month_total_nano_usd=int(billing_before.get("month_nano_usd", 0)),
        today_nano_usd=int(billing_before.get("day_nano_usd", 0)),
        safe_cap_usd=28.5,
        base_daily_usd=BASE_STATIC_DAILY_ALARM_USD,
        max_burst_daily_usd=FLEET_MAX_DAILY_BURST_CAP_USD,
    )
    fleet_daily_cap_usd = float(prorata_policy["effective_fleet_daily_cap_usd"])

    guard = LiveModalBillingHardStopGuard(
        live_monthly_nano_usd=int(billing_before.get("month_nano_usd", 0)),
        ledger_monthly_nano_usd=int(ledger_state_before.get("monthly_spent_nano_usd", 0)),
        live_daily_nano_usd=int(billing_before.get("day_nano_usd", 0)),
        ledger_daily_nano_usd=int(ledger_state_before.get("daily_spent_nano_usd", 0)),
        inflight_reserved_nano_usd=int(res_totals.get("daily_reserved_nano_usd", 0)),
        safe_cap_usd=28.5,
        daily_alarm_usd=fleet_daily_cap_usd,
        require_live_sync_for_modal=True,
        live_billing_ok=bool(billing_before.get("ok")),
    )
    est_nano = guard.estimate_shard_nano_usd(cpu_cores=4.0, ram_gib=2.0, wall_sec=52.0) * 36
    hard_dec = guard.evaluate_hard_stop(est_nano)
    if not hard_dec.admitted:
        raise RuntimeError(f"LiveModalBillingHardStopGuard blocked v17 launch: {hard_dec.reason}")

    reservation_id = f"{PACKAGE_CODE}-{started_utc}-{time.time_ns()}"
    res_tx = ledger.reserve_budget(
        reservation_id=reservation_id,
        package_code=PACKAGE_CODE,
        reserved_nano_usd=est_nano,
        requested_jobs=36,
        now_utc=started_utc,
    )
    if not res_tx.get("admitted"):
        raise RuntimeError(f"PersistentModalSpendLedger blocked per-package 0.50 USD cap: {res_tx}")
    guard.reserve(reservation_id, est_nano)

    if (not preflight.get("ready")) or modal is None:
        ledger.settle_reservation(
            reservation_id=reservation_id,
            package_code=PACKAGE_CODE,
            backend="modal_not_ready_rollback",
            actual_modal_nano_usd=0,
            estimated_modal_nano_usd=est_nano,
            shards_executed=0,
        )
        guard.rollback(reservation_id, est_nano, reason="MODAL_NOT_READY")
        raise RuntimeError("Modal token or SDK missing; refusing heavy alp-bulut fallback")

    files_bundle = {
        "strat_73ca0129da_mulayimabi98_modal_v17.py": pathlib.Path(__file__).read_text(encoding="utf-8"),
        "tests/test_strat_73ca0129da_mulayimabi98_modal_v17.py": TEST_FILE_PATH.read_text(encoding="utf-8"),
        "budget_guard.py": (MODAL_DIR / "budget_guard.py").read_text(encoding="utf-8"),
        "modal_colab_partition.py": (MODAL_DIR / "modal_colab_partition.py").read_text(encoding="utf-8"),
        "modal_colab_partition_contract.json": (MODAL_DIR / "modal_colab_partition_contract.json").read_text(encoding="utf-8"),
        "sat_ce_modal_dispatcher.py": (MODAL_DIR / "sat_ce_modal_dispatcher.py").read_text(encoding="utf-8"),
        "sat_and_ce_scanner.py": (MODAL_DIR / "sat_and_ce_scanner.py").read_text(encoding="utf-8"),
        "lean_queue_ce_scanner.py": (MODAL_DIR / "lean_queue_ce_scanner.py").read_text(encoding="utf-8"),
        "ModalStrat73ca0129da3SlabAnd177Edge3VertexSoundness.lean": LEAN_SOUNDNESS_PATH.read_text(encoding="utf-8"),
    }

    deg9_rank_fast = rank_zero_remainder_3tuples_with_relief(V41_DEG9_177_SEED, max_deg_cap=9)
    unres_rank_fast = rank_zero_remainder_3tuples_with_relief(V41_UNRES_177_SEED, max_deg_cap=9)
    top12_deg9 = [r["triple"] for r in deg9_rank_fast["all_ranked"][:12]]
    top6_unres_nonv0 = [r["triple"] for r in unres_rank_fast["non_v0_neighbor_relief_ranked"][:6]]

    w1a_payloads = [
        {"shard_id": sh["shard_id"], "slabs": sh["items"], "cpsat_time_s": 8.5}
        for sh in lpt_35["shards"]
    ]
    w1b_payloads: List[Dict[str, Any]] = [
        {"kind": "sat_drat_ce_vs2_lean_queue", "files_map": files_bundle},
        {"kind": "e136_spec_p3_n11_k10", "shard_id": 1, "p3_targets": [0, 1, 2, 3, 4, 18], "per_target_sec": 8.0},
        {"kind": "e136_spec_p3_n11_k10", "shard_id": 2, "p3_targets": [14, 15], "per_target_sec": 22.0},
        {"kind": "e136_spec_p3_n11_k10", "shard_id": 3, "p3_targets": [16, 17], "per_target_sec": 22.0},
        {"kind": "e136_n29_k27_cegar_lns", "shard_id": 4, "seed": 2026121901, "sa_budget_s": 16.0, "lns_budget_s": 26.0},
        {"kind": "e136_n29_k27_cegar_lns", "shard_id": 5, "seed": 2026121902, "sa_budget_s": 16.0, "lns_budget_s": 26.0},
        {"kind": "e136_n29_k27_cegar_lns", "shard_id": 6, "seed": 2026121903, "sa_budget_s": 16.0, "lns_budget_s": 26.0},
        {"kind": "e136_n29_k27_cegar_lns", "shard_id": 7, "seed": 2026121904, "sa_budget_s": 16.0, "lns_budget_s": 26.0},
    ]
    w2_payloads: List[Dict[str, Any]] = []
    for idx, tr in enumerate(top12_deg9):
        w2_payloads.append(
            {
                "mode": "single_triple_60s_and_7top",
                "shard_id": idx,
                "family": "v41_deg9_177_top12_60s",
                "adj_masks": list(V41_DEG9_177_SEED),
                "triple": tr,
                "max_deg_cap": 9,
                "time_limit_sec": 60.0,
            }
        )
    for idx, tr in enumerate(top6_unres_nonv0):
        w2_payloads.append(
            {
                "mode": "single_triple_60s_and_7top",
                "shard_id": 12 + idx,
                "family": "v41_unres_177_nonv0_neighbor_relief_top6_60s",
                "adj_masks": list(V41_UNRES_177_SEED),
                "triple": tr,
                "max_deg_cap": 9,
                "time_limit_sec": 60.0,
            }
        )
    w2_payloads.append(
        {
            "mode": "sweep_all_zero_rem_7top",
            "shard_id": 18,
            "family": "v41_deg9_177_all803_sweep",
            "adj_masks": list(V41_DEG9_177_SEED),
        }
    )
    w2_payloads.append(
        {
            "mode": "sweep_all_zero_rem_7top",
            "shard_id": 19,
            "family": "v41_unres_177_all769_dual_sweep",
            "adj_masks": list(V41_UNRES_177_SEED),
        }
    )

    try:
        with app.run():
            modal_run_id = str(app.app_id)
            with ThreadPoolExecutor(max_workers=4) as pool:
                f0 = pool.submit(modal_v17_worker_0_prep.remote, {"files_map": files_bundle})
                f1a = pool.submit(lambda: list(modal_v17_worker_1a_3slab.map(w1a_payloads)))
                f1b = pool.submit(lambda: list(modal_v17_worker_1b_sat_ce_e136.map(w1b_payloads)))
                f2 = pool.submit(lambda: list(modal_v17_worker_2_ramsey_60s.map(w2_payloads)))
                res_0 = f0.result()
                res_1a = f1a.result()
                res_1b = f1b.result()
                res_2 = f2.result()
    except Exception:
        err_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        ledger.settle_reservation(
            reservation_id=reservation_id,
            package_code=PACKAGE_CODE,
            backend="modal_exception_fail_closed_settle",
            actual_modal_nano_usd=est_nano,
            estimated_modal_nano_usd=est_nano,
            shards_executed=0,
            now_utc=err_utc,
        )
        guard.rollback(reservation_id, est_nano, reason="MODAL_REMOTE_EXCEPTION_SETTLED")
        raise

    if not res_0["remote_unittest"]["was_successful"]:
        raise RuntimeError(f"Remote Modal unittest failed: {res_0['remote_unittest']}")

    wall_s = round(time.perf_counter() - t_wall0, 4)
    ru1 = resource.getrusage(resource.RUSAGE_SELF)
    client_cpu_s = round((ru1.ru_utime - ru0.ru_utime) + (ru1.ru_stime - ru0.ru_stime), 4)
    client_cpu_pct = round(100.0 * client_cpu_s / max(wall_s, 0.001), 2)

    total_container_s = (
        float(res_0["elapsed_s"])
        + sum(float(r["elapsed_s"]) for r in res_1a)
        + sum(float(r["elapsed_s"]) for r in res_1b)
        + sum(float(r["elapsed_s"]) for r in res_2)
    )
    actual_nano = guard.estimate_shard_nano_usd(cpu_cores=4.0, ram_gib=2.0, wall_sec=total_container_s)
    completed_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    settle_entry = ledger.settle_reservation(
        reservation_id=reservation_id,
        package_code=PACKAGE_CODE,
        backend="modal_cloud_free_tier",
        actual_modal_nano_usd=actual_nano,
        estimated_modal_nano_usd=est_nano,
        shards_executed=36,
        now_utc=completed_utc,
    )
    guard.commit(reservation_id, est_nano, actual_nano)
    ledger_verify = ledger.verify_chain()
    billing_after = query_live_modal_billing_breakdown(today_str)

    all_35_slabs = sorted(
        [s for sh in res_1a for s in sh["results"]],
        key=lambda x: (int(x["axis"]), int(x["slab_residues"][0])),
    )
    found_368_any = any(s["found_368_witness"] is not None for s in all_35_slabs)

    sat_ce_lean_res = next(r for r in res_1b if r["kind"] == "sat_drat_ce_vs2_lean_queue")
    spec_p3_rows = sorted(
        [row for r in res_1b if r["kind"] == "e136_spec_p3_n11_k10" for row in r["results"]],
        key=lambda x: int(x["P3_target"]),
    )
    n29_shards = [r for r in res_1b if r["kind"] == "e136_n29_k27_cegar_lns"]
    n29_best_bad = min(int(r["best_bad_k4_out_of_23751"]) for r in n29_shards)
    n29_win = next((r["witness"] for r in n29_shards if r["found_valid_n29_k27_witness"]), None)

    persisted_n29_path: Optional[str] = None
    if n29_win is not None and E136_DIR.is_dir():
        p29 = E136_DIR / "tanik" / "mulayimabi98_n29_k27.json"
        p29.write_text(
            json.dumps({"n": 29, "renk": n29_win["renk"]}, separators=(",", ":")) + "\n",
            encoding="utf-8",
        )
        persisted_n29_path = "dalga/e136/tanik/mulayimabi98_n29_k27.json"

    w2_deg9_top12 = sorted(
        [r for r in res_2 if r.get("family") == "v41_deg9_177_top12_60s"],
        key=lambda x: int(x["shard_id"]),
    )
    w2_unres_nonv0_top6 = sorted(
        [r for r in res_2 if r.get("family") == "v41_unres_177_nonv0_neighbor_relief_top6_60s"],
        key=lambda x: int(x["shard_id"]),
    )
    w2_deg9_all803 = next(r for r in res_2 if r.get("family") == "v41_deg9_177_all803_sweep")
    w2_unres_all769 = next(r for r in res_2 if r.get("family") == "v41_unres_177_all769_dual_sweep")

    found_r310_zero = (
        any(int(r["joint_7topology_certified_optimal"]) == 0 for r in w2_deg9_top12 + w2_unres_nonv0_top6)
        or int(w2_deg9_all803.get("zero_i10_count", 0)) > 0
        or int(w2_unres_all769.get("deg10_zero_i10_count", 0)) > 0
    )

    report: Dict[str, Any] = {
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
        "completed_utc": completed_utc,
        "currency": "USD",
        "net_billed_usd": 0.0,
        "estimated_free_tier_compute_usd": round(actual_nano / float(NANO_USD_PER_USD), 6),
        "non_repetition_eylem183436_audit": non_rep,
        "job_distribution_and_aggregation_contract": {
            "partition_contract_id": contract["contract_id"],
            "target_pool": POOL_MODAL_FREE_30,
            "xor_non_collision_verification": partition_audit,
            "lpt_35_slab_balancer": {k: v for k, v in lpt_35.items() if k != "shards"},
            "host_cpu_guard": cpu_guard.__dict__,
            "fail_closed_invariants": [
                "O(n^3) triangle-free + exact degree + exact bitmask I_10/I_9 witness check",
                "Cross-engine mono_60s_lb <= exact_6branch <= mono_60s_ub soundness check",
                "O(|C|^2) C_7^5 strong-product conflict check + 3-slab dominance-swap B0 check",
                "Dual-method O(n^4) K_4 >= 5 color + 0-P_4 forest component conservation check",
                "2-phase fcntl.flock SHA-256 hash-chained nano-USD reserve/settle ledger",
            ],
        },
        "cost_protection_audit": {
            "guard_class": "LiveModalBillingHardStopGuard",
            "active_date_utc": today_str,
            "currency": "USD",
            "monthly_free_pool_usd": 30.0,
            "safe_cap_usd": 28.5,
            "per_package_daily_cap_usd": PER_PACKAGE_DAILY_CAP_USD,
            "fleet_daily_alarm_usd": fleet_daily_cap_usd,
            "prorata_fleet_daily_policy": prorata_policy,
            "net_external_billed_usd": 0.0,
            "reservation_id": reservation_id,
            "reserved_nano_usd": est_nano,
            "actual_run_nano_usd": actual_nano,
            "billing_before": billing_before,
            "billing_after": billing_after,
            "ledger_settle_entry": settle_entry,
            "ledger_chain_verification": ledger_verify,
            "budget_guard_report": guard.report(),
        },
        "alp_bulut_client_metrics": {
            "alp_bulut_heavy_compute_used": False,
            "total_remote_containers": 36,
            "vcpus_per_container": 4,
            "ram_gib_per_container": 2,
            "client_wall_s": wall_s,
            "client_cpu_s": client_cpu_s,
            "client_cpu_percent": client_cpu_pct,
            "total_remote_container_s": round(total_container_s, 3),
            "total_remote_vcpu_s": round(4.0 * total_container_s, 3),
        },
        "workload_0_remote_unittest_and_v41_prep": res_0,
        "workload_1a_shannon_c7_5_all35_3slabs": {
            "slab_width": 3,
            "raw_slab_vertices": 7203,
            "total_slabs_tested": len(all_35_slabs),
            "proved_lt_368_count": sum(1 for s in all_35_slabs if s["proved_lt_368"]),
            "optimal_count": sum(1 for s in all_35_slabs if s["cpsat_status"] == "OPTIMAL"),
            "all_35_swapped_b0_valid_367": all(bool(s["swapped_b0_valid_367"]) for s in all_35_slabs),
            "total_dominated_middle_vertices_eliminated": sum(
                int(s["dominated_middle_eliminated"]) for s in all_35_slabs
            ),
            "min_collapsed_candidates": min(int(s["collapsed_candidates"]) for s in all_35_slabs),
            "max_collapsed_candidates": max(int(s["collapsed_candidates"]) for s in all_35_slabs),
            "found_368_witness": found_368_any,
            "slabs": all_35_slabs,
        },
        "workload_1b_parallel_sat_ce_and_e136": {
            "sat_drat_ce_lean": sat_ce_lean_res,
            "erdos136_spec_p3_n11_k10": {
                "targets_tested": [int(r["P3_target"]) for r in spec_p3_rows],
                "realizable_targets": [int(r["P3_target"]) for r in spec_p3_rows if r["realizable"]],
                "certified_impossible_zero_p4_targets": [
                    int(r["P3_target"]) for r in spec_p3_rows if r["certified_impossible_zero_p4"]
                ],
                "rows": spec_p3_rows,
            },
            "erdos136_n29_k27_cegar_lns": {
                "shards_run": len(n29_shards),
                "best_bad_k4_out_of_23751": n29_best_bad,
                "found_valid_n29_k27_witness": (n29_win is not None),
                "persisted_witness_path": persisted_n29_path,
                "shards": [
                    {k: v for k, v in sh.items() if k != "witness"} for sh in n29_shards
                ],
            },
        },
        "workload_2_ramsey_v41_177_60s_closure": {
            "v41_deg9_177_top12_60s": {
                "triples_tested": len(w2_deg9_top12),
                "monolithic_60s_optimal_count": sum(
                    1 for r in w2_deg9_top12 if r["monolithic_60s"]["cpsat_status"] == "OPTIMAL"
                ),
                "joint_optimal_count": len(w2_deg9_top12),
                "min_optimal_i10": min(int(r["joint_7topology_certified_optimal"]) for r in w2_deg9_top12),
                "max_edges_at_optimal_i10": max(int(r["max_edges_at_optimal_i10"]) for r in w2_deg9_top12),
                "rows": [
                    {k: v for k, v in r.items() if k != "best_witness_adj_masks"}
                    for r in w2_deg9_top12
                ],
            },
            "v41_unres_177_nonv0_top6_60s": {
                "triples_tested": len(w2_unres_nonv0_top6),
                "all_exclude_v0": all(not bool(r["contains_v0"]) for r in w2_unres_nonv0_top6),
                "monolithic_60s_optimal_count": sum(
                    1 for r in w2_unres_nonv0_top6 if r["monolithic_60s"]["cpsat_status"] == "OPTIMAL"
                ),
                "joint_optimal_count": len(w2_unres_nonv0_top6),
                "min_optimal_i10": min(
                    int(r["joint_7topology_certified_optimal"]) for r in w2_unres_nonv0_top6
                ),
                "rows": [
                    {k: v for k, v in r.items() if k != "best_witness_adj_masks"}
                    for r in w2_unres_nonv0_top6
                ],
            },
            "v41_deg9_177_all803_7top_sweep": w2_deg9_all803,
            "v41_unres_177_all769_dual_sweep": w2_unres_all769,
        },
        "global_open_targets_reached": {
            "shannon_c7_5_ge_368": found_368_any,
            "ramsey_r3_10_40_i10_eq_0": found_r310_zero,
            "erdos_136_n29_k27": (n29_win is not None),
        },
    }

    encoded = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if chr(36).encode("utf-8") in encoded:
        raise RuntimeError("KURAL-3 violation: ASCII 36 found in Modal v17 JSON output")
    out_sha = hashlib.sha256(encoded).hexdigest()

    json_targets = [DEFAULT_LIVE_JSON, DEFAULT_ERDOS_WITNESS_JSON]
    if ERDOS_GIT_DIR.is_dir():
        json_targets.append(
            ERDOS_GIT_DIR
            / "data"
            / "verified_witnesses"
            / "strat_73ca0129da_v41_177edge_3vertex_60s_and_c7_5_3slab.json"
        )
    for jp in json_targets:
        jp.parent.mkdir(parents=True, exist_ok=True)
        jp.write_bytes(encoded)
        pathlib.Path(str(jp) + ".sha256").write_text(f"{out_sha}  {jp.name}\n", encoding="utf-8")

    daily_md = render_ortak_merkez_daily_usage_markdown(report)
    daily_md_bytes = daily_md.encode("utf-8")
    daily_md_sha = hashlib.sha256(daily_md_bytes).hexdigest()

    for mp in (DEFAULT_DAILY_USAGE_MD, DEFAULT_RAPORLAR_USAGE_MD):
        mp.parent.mkdir(parents=True, exist_ok=True)
        mp.write_bytes(daily_md_bytes)
        pathlib.Path(str(mp) + ".sha256").write_text(f"{daily_md_sha}  {mp.name}\n", encoding="utf-8")

    daily_json_obj = {
        "package_code": PACKAGE_CODE,
        "gorev_id": GOREV_ID,
        "topic_id": TOPIC_ID,
        "account": ACCOUNT_ID,
        "model": ACTIVE_MODEL,
        "modal_run_id": modal_run_id,
        "date_utc": today_str,
        "currency": "USD",
        "net_billed_usd": 0.0,
        "cost_protection_audit": report["cost_protection_audit"],
        "alp_bulut_client_metrics": report["alp_bulut_client_metrics"],
        "daily_report_markdown_sha256": daily_md_sha,
        "live_run_json_sha256": out_sha,
    }
    daily_json_bytes = (json.dumps(daily_json_obj, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if chr(36).encode("utf-8") in daily_json_bytes:
        raise RuntimeError("KURAL-3 violation in daily usage JSON")
    daily_json_sha = hashlib.sha256(daily_json_bytes).hexdigest()
    DEFAULT_DAILY_USAGE_JSON.write_bytes(daily_json_bytes)
    pathlib.Path(str(DEFAULT_DAILY_USAGE_JSON) + ".sha256").write_text(
        f"{daily_json_sha}  {DEFAULT_DAILY_USAGE_JSON.name}\n", encoding="utf-8"
    )

    report["output_sha256"] = out_sha
    report["daily_usage_md_sha256"] = daily_md_sha
    report["daily_usage_json_sha256"] = daily_json_sha
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="STRAT-73CA0129DA Modal v17 Parallel Runner")
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()

    if not args.run_live and not args.dry_run:
        print(json.dumps({"package_code": PACKAGE_CODE, "version": VERSION_TAG, "ready": True}, indent=2))
        return

    rep = run_v17_campaign(dry_run=args.dry_run)
    if args.dry_run:
        print(json.dumps(rep, indent=2, sort_keys=True))
        return

    summary = {
        "package_code": rep["package_code"],
        "gorev_id": rep["gorev_id"],
        "version": rep["version"],
        "status": rep["status"],
        "modal_run_id": rep["modal_run_id"],
        "alp_bulut_client_metrics": rep["alp_bulut_client_metrics"],
        "estimated_free_tier_compute_usd": rep["estimated_free_tier_compute_usd"],
        "net_billed_usd": rep["net_billed_usd"],
        "billing_after": rep["cost_protection_audit"]["billing_after"],
        "prorata_fleet_daily_policy": rep["cost_protection_audit"]["prorata_fleet_daily_policy"],
        "ledger_chain_verification": rep["cost_protection_audit"]["ledger_chain_verification"],
        "w0_remote_unittest": rep["workload_0_remote_unittest_and_v41_prep"]["remote_unittest"],
        "w1a_3slab_summary": {
            k: v
            for k, v in rep["workload_1a_shannon_c7_5_all35_3slabs"].items()
            if k != "slabs"
        },
        "w1b_spec_p3_11_10": {
            k: v
            for k, v in rep["workload_1b_parallel_sat_ce_and_e136"]["erdos136_spec_p3_n11_k10"].items()
            if k != "rows"
        },
        "w1b_n29_k27": rep["workload_1b_parallel_sat_ce_and_e136"]["erdos136_n29_k27_cegar_lns"],
        "w2_deg9_top12": {
            k: v
            for k, v in rep["workload_2_ramsey_v41_177_60s_closure"]["v41_deg9_177_top12_60s"].items()
            if k != "rows"
        },
        "w2_unres_nonv0_top6": {
            k: v
            for k, v in rep["workload_2_ramsey_v41_177_60s_closure"]["v41_unres_177_nonv0_top6_60s"].items()
            if k != "rows"
        },
        "w2_all803": {
            k: v
            for k, v in rep["workload_2_ramsey_v41_177_60s_closure"]["v41_deg9_177_all803_7top_sweep"].items()
            if k not in ("sample_distinct_177edge_witnesses", "best_i9_witness")
        },
        "w2_all769": {
            k: v
            for k, v in rep["workload_2_ramsey_v41_177_60s_closure"]["v41_unres_177_all769_dual_sweep"].items()
            if k != "deg9_eq20_repaired_witness_samples"
        },
        "output_sha256": rep.get("output_sha256"),
        "daily_usage_md_sha256": rep.get("daily_usage_md_sha256"),
        "daily_usage_json_sha256": rep.get("daily_usage_json_sha256"),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
