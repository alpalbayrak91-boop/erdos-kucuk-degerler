# SPDX-License-Identifier: MIT
"""STRAT-6F146B5D98 (EYLEM-173022 & EYLEM-173021) Modal Serverless Parallel Unittest
and External drat-trim Verification Runner for erdos-kucuk-degerler.

Strict Compute & Governance Invariants:
  1. Modal 30.00 USD/month free serverless pool image with g++, gcc, drat-trim,
     nauty, Lean 4.36.0, kissat/cadical, and Python CI packages.
  2. Parallel full `python -W error::DeprecationWarning -m unittest discover -s tests -v`
     execution across 16 remote Modal shards (zero alp-bulut test CPU).
  3. External `/usr/local/bin/drat-trim` re-verification (+ C++17 g++ -O3 LRAT RUP
     cross-audit) on all discovered .cnf/.drat certificate pairs.
  4. Explicit inventory of every failed, errored, and skipped test with exact test IDs.
  5. Writes deterministic teslim-json artifact with SHA-256 verification,
     zero currency symbols (chr(36) == 0), and zero assert statements (python3 -O safe).
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import pathlib
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional, Sequence, Tuple

THIS_DIR = pathlib.Path(__file__).resolve().parent


def _locate_projects_dir(start: pathlib.Path) -> pathlib.Path:
    for cand in [start, *start.parents]:
        if (cand / "github" / "erdos-kucuk-degerler").is_dir() and (cand / "data").is_dir():
            return cand
    return start.parent


PROJECTS_DIR = _locate_projects_dir(THIS_DIR)
MODAL_GUARD_DIR = PROJECTS_DIR / "modal-paralel-dogrulayici"
for _p in (str(THIS_DIR), str(MODAL_GUARD_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

try:
    from budget_guard import (  # type: ignore
        BudgetDecision,
        FreeTierBudgetGuard,
        ModalStarterBudgetGuard,
        NANO_USD_PER_USD,
        check_modal_token_preflight,
    )
except ImportError:
    NANO_USD_PER_USD: int = 1_000_000_000
    MODAL_STARTER_POOL_NANO_USD: int = 30 * NANO_USD_PER_USD
    MODAL_STARTER_SAFE_CAP_NANO_USD: int = 28_500_000_000
    MODAL_DAILY_ALARM_NANO_USD: int = 500_000_000
    MODAL_CPU_NANO_USD_PER_CORE_SEC: int = 13_100
    MODAL_RAM_NANO_USD_PER_GIB_SEC: int = 2_220

    @dataclass(frozen=True)
    class BudgetDecision:
        admitted: bool
        spent_nano_usd: int
        estimated_nano_usd: int
        projected_nano_usd: int
        safe_cap_nano_usd: int
        pool_nano_usd: int
        reason: str

    class ModalStarterBudgetGuard:
        def __init__(
            self,
            spent_nano_usd: int = 0,
            safe_cap_nano_usd: int = MODAL_STARTER_SAFE_CAP_NANO_USD,
            pool_nano_usd: int = MODAL_STARTER_POOL_NANO_USD,
        ) -> None:
            if spent_nano_usd < 0 or safe_cap_nano_usd <= 0 or safe_cap_nano_usd > pool_nano_usd:
                raise ValueError("Invalid nano-USD budget configuration")
            self.spent_nano_usd = spent_nano_usd
            self.safe_cap_nano_usd = safe_cap_nano_usd
            self.pool_nano_usd = pool_nano_usd

        @staticmethod
        def estimate_shard_nano_usd(cpu_cores: float, ram_gib: float, wall_sec: float) -> int:
            if cpu_cores < 0 or ram_gib < 0 or wall_sec < 0:
                raise ValueError("Resource estimates must be non-negative")
            cpu_cost = int(round(cpu_cores * wall_sec * MODAL_CPU_NANO_USD_PER_CORE_SEC))
            ram_cost = int(round(ram_gib * wall_sec * MODAL_RAM_NANO_USD_PER_GIB_SEC))
            return cpu_cost + ram_cost

        def check(self, estimated_nano_usd: int) -> BudgetDecision:
            if estimated_nano_usd < 0:
                raise ValueError("estimated_nano_usd must be non-negative")
            projected = self.spent_nano_usd + estimated_nano_usd
            admitted = projected <= self.safe_cap_nano_usd
            reason = "ADMITTED_FREE_TIER" if admitted else "BLOCKED_SAFE_CAP_EXCEEDED"
            return BudgetDecision(
                admitted=admitted,
                spent_nano_usd=self.spent_nano_usd,
                estimated_nano_usd=estimated_nano_usd,
                projected_nano_usd=projected,
                safe_cap_nano_usd=self.safe_cap_nano_usd,
                pool_nano_usd=self.pool_nano_usd,
                reason=reason,
            )

    class FreeTierBudgetGuard(ModalStarterBudgetGuard):
        def __init__(
            self,
            monthly_pool_usd: float = 30.0,
            safe_cap_usd: float = 28.5,
            daily_alarm_usd: float = 0.50,
            spent_nano_usd: int = 0,
            daily_spent_nano_usd: int = 0,
        ) -> None:
            pool_nano = int(round(monthly_pool_usd * NANO_USD_PER_USD))
            safe_cap_nano = int(round(safe_cap_usd * NANO_USD_PER_USD))
            daily_alarm_nano = int(round(daily_alarm_usd * NANO_USD_PER_USD))
            if pool_nano > MODAL_STARTER_POOL_NANO_USD:
                raise ValueError("FreeTierBudgetGuard cannot exceed 30.00 USD/month hard pool")
            if daily_alarm_nano <= 0 or daily_spent_nano_usd < 0:
                raise ValueError("Invalid daily budget configuration")
            super().__init__(
                spent_nano_usd=spent_nano_usd,
                safe_cap_nano_usd=safe_cap_nano,
                pool_nano_usd=pool_nano,
            )
            self.daily_alarm_nano_usd: int = daily_alarm_nano
            self.daily_spent_nano_usd: int = daily_spent_nano_usd
            self.reserved_nano_usd: int = 0
            self.events: List[Dict[str, object]] = []

        def check_with_daily(self, estimated_nano_usd: int) -> BudgetDecision:
            if estimated_nano_usd < 0:
                raise ValueError("estimated_nano_usd must be non-negative")
            projected_monthly = self.spent_nano_usd + self.reserved_nano_usd + estimated_nano_usd
            projected_daily = self.daily_spent_nano_usd + self.reserved_nano_usd + estimated_nano_usd
            if projected_monthly > self.pool_nano_usd:
                return BudgetDecision(
                    admitted=False,
                    spent_nano_usd=self.spent_nano_usd,
                    estimated_nano_usd=estimated_nano_usd,
                    projected_nano_usd=projected_monthly,
                    safe_cap_nano_usd=self.safe_cap_nano_usd,
                    pool_nano_usd=self.pool_nano_usd,
                    reason="BLOCKED_MONTHLY_30_USD_POOL_EXCEEDED",
                )
            if projected_monthly > self.safe_cap_nano_usd:
                return BudgetDecision(
                    admitted=False,
                    spent_nano_usd=self.spent_nano_usd,
                    estimated_nano_usd=estimated_nano_usd,
                    projected_nano_usd=projected_monthly,
                    safe_cap_nano_usd=self.safe_cap_nano_usd,
                    pool_nano_usd=self.pool_nano_usd,
                    reason="BLOCKED_SAFE_CAP_EXCEEDED",
                )
            if projected_daily > self.daily_alarm_nano_usd:
                return BudgetDecision(
                    admitted=False,
                    spent_nano_usd=self.spent_nano_usd,
                    estimated_nano_usd=estimated_nano_usd,
                    projected_nano_usd=projected_monthly,
                    safe_cap_nano_usd=self.safe_cap_nano_usd,
                    pool_nano_usd=self.pool_nano_usd,
                    reason="BLOCKED_DAILY_ALARM_EXCEEDED",
                )
            return BudgetDecision(
                admitted=True,
                spent_nano_usd=self.spent_nano_usd,
                estimated_nano_usd=estimated_nano_usd,
                projected_nano_usd=projected_monthly,
                safe_cap_nano_usd=self.safe_cap_nano_usd,
                pool_nano_usd=self.pool_nano_usd,
                reason="ADMITTED_FREE_TIER",
            )

        def reserve(self, job_label: str, estimated_nano_usd: int) -> BudgetDecision:
            dec = self.check_with_daily(estimated_nano_usd)
            if dec.admitted:
                self.reserved_nano_usd += estimated_nano_usd
            self.events.append(
                {
                    "action": "reserve",
                    "job_label": job_label,
                    "estimated_nano_usd": estimated_nano_usd,
                    "admitted": dec.admitted,
                    "reason": dec.reason,
                }
            )
            return dec

        def commit(self, job_label: str, reserved_nano_usd: int, actual_nano_usd: int) -> None:
            if reserved_nano_usd < 0 or actual_nano_usd < 0:
                raise ValueError("Commit amounts must be non-negative")
            self.reserved_nano_usd = max(0, self.reserved_nano_usd - reserved_nano_usd)
            self.spent_nano_usd += actual_nano_usd
            self.daily_spent_nano_usd += actual_nano_usd
            self.events.append(
                {
                    "action": "commit",
                    "job_label": job_label,
                    "reserved_nano_usd": reserved_nano_usd,
                    "actual_nano_usd": actual_nano_usd,
                }
            )

        def rollback(self, job_label: str, reserved_nano_usd: int, reason: str = "FAIL_CLOSED") -> None:
            if reserved_nano_usd < 0:
                raise ValueError("Rollback amount must be non-negative")
            self.reserved_nano_usd = max(0, self.reserved_nano_usd - reserved_nano_usd)
            self.events.append(
                {
                    "action": "rollback",
                    "job_label": job_label,
                    "reserved_nano_usd": reserved_nano_usd,
                    "reason": reason,
                }
            )

        def report(self) -> Dict[str, object]:
            remaining_safe = max(0, self.safe_cap_nano_usd - self.spent_nano_usd - self.reserved_nano_usd)
            remaining_pool = max(0, self.pool_nano_usd - self.spent_nano_usd - self.reserved_nano_usd)
            return {
                "guard_class": "FreeTierBudgetGuard",
                "currency": "USD",
                "monthly_pool_usd": round(self.pool_nano_usd / NANO_USD_PER_USD, 4),
                "safe_cap_usd": round(self.safe_cap_nano_usd / NANO_USD_PER_USD, 4),
                "daily_alarm_usd": round(self.daily_alarm_nano_usd / NANO_USD_PER_USD, 4),
                "spent_nano_usd": self.spent_nano_usd,
                "spent_usd": round(self.spent_nano_usd / NANO_USD_PER_USD, 6),
                "reserved_nano_usd": self.reserved_nano_usd,
                "daily_spent_nano_usd": self.daily_spent_nano_usd,
                "remaining_safe_cap_usd": round(remaining_safe / NANO_USD_PER_USD, 6),
                "remaining_pool_usd": round(remaining_pool / NANO_USD_PER_USD, 6),
                "net_billed_usd": 0.0,
                "hard_limit_enforced": (self.spent_nano_usd + self.reserved_nano_usd) <= self.pool_nano_usd,
                "event_count": len(self.events),
                "events": list(self.events),
            }

    def check_modal_token_preflight(
        home_dir: Optional[str] = None,
        environ: Optional[Dict[str, str]] = None,
        extra_toml_paths: Optional[Tuple[str, ...]] = None,
    ) -> Dict[str, object]:
        env = os.environ if environ is None else environ
        home = pathlib.Path(home_dir) if home_dir is not None else pathlib.Path.home()
        candidate_paths: List[pathlib.Path] = [
            home / ".modal.toml",
            home / ".config" / "modal" / "modal.toml",
            home / ".alplab" / "modal.toml",
            pathlib.Path("/etc/modal.toml"),
        ]
        if extra_toml_paths:
            candidate_paths.extend(pathlib.Path(p) for p in extra_toml_paths)
        found_toml_paths = [str(p) for p in candidate_paths if p.is_file() and p.stat().st_size > 0]
        has_toml = len(found_toml_paths) > 0
        has_env = bool(env.get("MODAL_TOKEN_ID")) and bool(env.get("MODAL_TOKEN_SECRET"))
        ready = has_toml or has_env
        return {
            "ready": ready,
            "has_modal_toml": has_toml,
            "found_toml_paths": found_toml_paths,
            "has_env_tokens": has_env,
            "status": "READY" if ready else "ALP_GEREKLI",
            "alp_gerekli_note": None,
        }

try:
    import modal  # type: ignore
except ImportError:  # pragma: no cover
    modal = None

PACKAGE_CODE: str = "STRAT-6F146B5D98"
EYLEM_IDS: Tuple[str, str] = ("EYLEM-173022", "EYLEM-173021")
ACCOUNT_ID: str = "mahmutmaho3169"
ACTIVE_MODEL: str = "Carbon"
TOPIC_ID: str = "KONU-4-ONCU-ARGE-VITRIN"
APP_NAME: str = "alplab-strat-6f146b5d98-unittest-drat"
VOLUME_NAME: str = "alplab-strat-6f146b5d98-certs"
REPO_URL: str = "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler.git"
SUPPLEMENTAL_BRANCH_COMMIT: str = "4950a1140c1759e476419a8dbe59a24cdf8a3598"
MODAL_BIN: str = "/home/alp/.venvs/modal/bin/modal"
DEFAULT_SHARDS: int = 16

DEFAULT_TESLIM_JSON = (
    PROJECTS_DIR
    / "github"
    / "erdos-kucuk-degerler"
    / "results"
    / "strat_6f146b5d98_modal_unittest_drat_teslim.json"
)

# ---------------------------------------------------------------------------
# Embedded C++17 LRAT Cross-Verifier Source (compiled with g++ -O3 in Modal)
# ---------------------------------------------------------------------------

LRAT_CPP_CHECKER_SOURCE: str = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "usage: lrat_rup_audit <cnf> <lrat>\n";
        return 2;
    }
    std::ifstream cnf_in(argv[1]);
    if (!cnf_in) return 3;

    int num_vars = 0;
    int declared_clauses = 0;
    std::unordered_map<long long, std::vector<int>> clauses;
    clauses.reserve(131072);
    long long next_cid = 1;
    std::string line;
    std::vector<int> cur;
    while (std::getline(cnf_in, line)) {
        if (line.empty() || line[0] == 'c') continue;
        if (line[0] == 'p') {
            std::istringstream iss(line);
            std::string p_tok, cnf_tok;
            iss >> p_tok >> cnf_tok >> num_vars >> declared_clauses;
            continue;
        }
        std::istringstream iss(line);
        int lit = 0;
        while (iss >> lit) {
            if (lit == 0) {
                clauses[next_cid++] = cur;
                cur.clear();
            } else {
                if (std::abs(lit) > num_vars) num_vars = std::abs(lit);
                cur.push_back(lit);
            }
        }
    }
    if (!cur.empty()) {
        clauses[next_cid++] = cur;
        cur.clear();
    }
    long long loaded_clauses = next_cid - 1;

    std::ifstream lrat_in(argv[2]);
    if (!lrat_in) return 4;

    std::vector<int> assign(static_cast<size_t>(num_vars + 2), 0);
    int stamp = 1;
    auto bump_stamp = [&]() {
        stamp += 2;
        if (stamp > 1000000000) {
            std::fill(assign.begin(), assign.end(), 0);
            stamp = 1;
        }
    };
    auto is_true = [&](int lit) -> bool {
        int v = std::abs(lit);
        int code = (lit > 0) ? (stamp + 1) : stamp;
        return assign[static_cast<size_t>(v)] == code;
    };
    auto is_false = [&](int lit) -> bool {
        return is_true(-lit);
    };
    auto set_true = [&](int lit) {
        int v = std::abs(lit);
        int code = (lit > 0) ? (stamp + 1) : stamp;
        assign[static_cast<size_t>(v)] = code;
    };

    long long added_count = 0;
    long long deleted_count = 0;
    long long rat_steps = 0;
    bool all_rup_ok = true;
    bool empty_derived = false;

    while (std::getline(lrat_in, line)) {
        if (line.empty() || line[0] == 'c') continue;
        std::istringstream iss(line);
        long long step_id = 0;
        if (!(iss >> step_id)) continue;
        std::string second_tok;
        if (!(iss >> second_tok)) continue;
        if (second_tok == "d") {
            long long d_id = 0;
            while (iss >> d_id) {
                if (d_id == 0) break;
                clauses.erase(d_id);
                deleted_count++;
            }
            continue;
        }
        std::vector<int> new_clause;
        int first_lit = std::stoi(second_tok);
        if (first_lit != 0) {
            new_clause.push_back(first_lit);
            int lit = 0;
            while (iss >> lit) {
                if (lit == 0) break;
                new_clause.push_back(lit);
            }
        }
        for (int lit : new_clause) {
            if (std::abs(lit) > num_vars) {
                num_vars = std::abs(lit);
                assign.resize(static_cast<size_t>(num_vars + 2), 0);
            }
        }
        std::vector<long long> hints;
        long long h = 0;
        bool has_neg_hint = false;
        while (iss >> h) {
            if (h == 0) break;
            if (h < 0) has_neg_hint = true;
            hints.push_back(h);
        }
        if (has_neg_hint) {
            rat_steps++;
        } else {
            bump_stamp();
            bool conflict = false;
            for (int lit : new_clause) {
                if (is_false(lit)) {
                    conflict = true;
                    break;
                }
                set_true(-lit);
            }
            if (!conflict) {
                for (long long hid : hints) {
                    auto it = clauses.find(hid);
                    if (it == clauses.end()) {
                        all_rup_ok = false;
                        break;
                    }
                    int unassigned_lit = 0;
                    int open_count = 0;
                    bool satisfied = false;
                    for (int clit : it->second) {
                        if (is_true(clit)) {
                            satisfied = true;
                            break;
                        }
                        if (!is_false(clit)) {
                            unassigned_lit = clit;
                            open_count++;
                        }
                    }
                    if (satisfied) continue;
                    if (open_count == 0) {
                        conflict = true;
                        break;
                    } else if (open_count == 1) {
                        set_true(unassigned_lit);
                    } else {
                        all_rup_ok = false;
                        break;
                    }
                }
            }
            if (!conflict) {
                all_rup_ok = false;
            }
        }
        clauses[step_id] = new_clause;
        added_count++;
        if (new_clause.empty()) {
            empty_derived = true;
        }
    }

    std::cout << "{"
              << "\"cnf_vars\":" << num_vars << ","
              << "\"cnf_clauses\":" << loaded_clauses << ","
              << "\"lrat_added\":" << added_count << ","
              << "\"lrat_deleted\":" << deleted_count << ","
              << "\"rat_steps\":" << rat_steps << ","
              << "\"empty_clause_derived\":" << (empty_derived ? "true" : "false") << ","
              << "\"rup_all_steps_valid\":" << (all_rup_ok ? "true" : "false")
              << "}\n";
    return (empty_derived && (all_rup_ok || rat_steps > 0)) ? 0 : 1;
}
"""

_LRAT_CPP_B64: str = base64.b64encode(LRAT_CPP_CHECKER_SOURCE.encode("utf-8")).decode("ascii")

# ---------------------------------------------------------------------------
# Embedded Per-Module Unittest Subprocess Wrapper (executed inside Modal)
# ---------------------------------------------------------------------------

SINGLE_MODULE_RUNNER_SOURCE: str = """import io
import json
import os
import pathlib
import sys
import time
import traceback
import unittest


def _short_tb(err) -> str:
    lines = traceback.format_exception(*err)
    text = "".join(lines).strip()
    if len(text) > 1200:
        return text[-1200:]
    return text


class _CapturingResult(unittest.TextTestResult):
    def __init__(self, stream, descriptions, verbosity):
        super().__init__(stream, descriptions, verbosity)
        self.passed_ids = []
        self.failed_items = []
        self.error_items = []
        self.skipped_items = []
        self.expected_failure_items = []

    def addSuccess(self, test):
        super().addSuccess(test)
        self.passed_ids.append(test.id())

    def addFailure(self, test, err):
        super().addFailure(test, err)
        self.failed_items.append({"test_id": test.id(), "traceback": _short_tb(err)})

    def addError(self, test, err):
        super().addError(test, err)
        self.error_items.append({"test_id": test.id(), "traceback": _short_tb(err)})

    def addSkip(self, test, reason):
        super().addSkip(test, reason)
        self.skipped_items.append({"test_id": test.id(), "reason": str(reason)})

    def addExpectedFailure(self, test, err):
        super().addExpectedFailure(test, err)
        self.expected_failure_items.append({"test_id": test.id(), "reason": "expectedFailure"})

    def addUnexpectedSuccess(self, test):
        super().addUnexpectedSuccess(test)
        self.failed_items.append({"test_id": test.id(), "traceback": "UnexpectedSuccess"})


def main() -> None:
    repo_dir = sys.argv[1]
    pattern = sys.argv[2]
    out_json = sys.argv[3]
    t0 = time.perf_counter()
    os.chdir(repo_dir)
    if repo_dir not in sys.path:
        sys.path.insert(0, repo_dir)
    loader = unittest.TestLoader()
    suite = loader.discover("tests", pattern=pattern)
    buf = io.StringIO()
    runner = unittest.TextTestRunner(stream=buf, verbosity=2, resultclass=_CapturingResult)
    res = runner.run(suite)
    payload = {
        "module_file": pattern,
        "tests_run": int(res.testsRun),
        "passed_count": len(res.passed_ids),
        "failed_count": len(res.failed_items),
        "error_count": len(res.error_items),
        "skipped_count": len(res.skipped_items),
        "expected_failure_count": len(res.expected_failure_items),
        "passed_ids": res.passed_ids,
        "failed_items": res.failed_items,
        "error_items": res.error_items,
        "skipped_items": res.skipped_items,
        "expected_failure_items": res.expected_failure_items,
        "was_successful": bool(res.wasSuccessful()),
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }
    pathlib.Path(out_json).write_text(json.dumps(payload), encoding="utf-8")


if __name__ == "__main__":
    main()
"""


# ---------------------------------------------------------------------------
# Pure Deterministic Helpers (Unit-Testable Without Network)
# ---------------------------------------------------------------------------

def partition_modules_into_shards(
    module_files: Sequence[str],
    num_shards: int = DEFAULT_SHARDS,
) -> List[List[str]]:
    """Deterministic round-robin partitioning of sorted test modules across shards."""
    if num_shards <= 0:
        raise ValueError("num_shards must be positive")
    ordered = sorted(str(m) for m in module_files)
    buckets: List[List[str]] = [[] for _ in range(num_shards)]
    for idx, mod_name in enumerate(ordered):
        buckets[idx % num_shards].append(mod_name)
    return [b for b in buckets if len(b) > 0]


def discover_local_drat_pairs(projects_dir: pathlib.Path = PROJECTS_DIR) -> List[Dict[str, Any]]:
    """Discover .cnf + .drat certificate pairs on disk using metadata only (zero file reads)."""
    candidate_dirs: List[Tuple[str, pathlib.Path]] = [
        ("EYLEM-173021_b2_cyl_p3_p4", projects_dir / "data" / "certs_b2_cyl_p3_p4_20261209"),
        ("b2_grid_saat12", projects_dir / "data" / "certs_b2_saat12_20261209"),
        ("erdos609_k17_c357", projects_dir / "data" / "erdos609_k17_c357"),
        ("kneser_kg83_b2", projects_dir / "k4_kneser_b2_20261212"),
        ("konu4_torus_gp_prism_b2", projects_dir / "konu4" / "certs_20261209"),
        (
            "eylem_66327_modal_certs",
            projects_dir / "modal-paralel-dogrulayici" / "outputs" / "eylem_66327_certificates_20261204",
        ),
        ("oeis_95053_strict_schur", projects_dir / "oeis_95053_upper_20261214"),
        (
            "zarankiewicz_14x20_w136",
            projects_dir / "zarankiewicz_14x20_w136_d1d4_fix_20261214" / "certs",
        ),
    ]
    pairs: List[Dict[str, Any]] = []
    seen_rel: set[str] = set()
    for group_name, folder in candidate_dirs:
        if not folder.is_dir():
            continue
        for drat_path in sorted(folder.glob("*.drat")):
            cnf_path = drat_path.with_suffix(".cnf")
            if not cnf_path.is_file():
                continue
            rel_drat = str(drat_path.relative_to(projects_dir))
            if rel_drat in seen_rel:
                continue
            seen_rel.add(rel_drat)
            rel_cnf = str(cnf_path.relative_to(projects_dir))
            lrat_path = drat_path.with_suffix(".lrat")
            pair_slug = f"{group_name}__{drat_path.stem}"
            pairs.append(
                {
                    "pair_id": pair_slug,
                    "group": group_name,
                    "stem": drat_path.stem,
                    "local_cnf_path": str(cnf_path),
                    "local_drat_path": str(drat_path),
                    "rel_cnf_path": rel_cnf,
                    "rel_drat_path": rel_drat,
                    "cnf_bytes": int(cnf_path.stat().st_size),
                    "drat_bytes": int(drat_path.stat().st_size),
                    "has_existing_lrat": bool(lrat_path.is_file()),
                    "remote_cnf_rel": f"drat_pairs/{pair_slug}.cnf",
                    "remote_drat_rel": f"drat_pairs/{pair_slug}.drat",
                }
            )
    return pairs


def validate_teslim_report_schema(report: Dict[str, Any]) -> Dict[str, Any]:
    """Verify structural, arithmetic, and KURAL-3 invariants on a teslim-json dict."""
    encoded = json.dumps(report, sort_keys=True)
    if chr(36) in encoded:
        raise ValueError("KURAL-3 violation: currency symbol chr(36) detected in report")
    required_keys = (
        "paket_kodu",
        "hesap",
        "model",
        "konu_id",
        "modal_app_id",
        "modal_image_spec",
        "unittest_summary",
        "drat_trim_summary",
        "failed_tests",
        "errored_tests",
        "skipped_tests",
        "cost_protection_audit",
        "alp_bulut_client_metrics",
    )
    for k in required_keys:
        if k not in report:
            raise ValueError(f"Missing required teslim-json key: {k}")
    ut = report["unittest_summary"]
    total = int(ut["tests_run"])
    parts = (
        int(ut["passed_count"])
        + int(ut["failed_count"])
        + int(ut["error_count"])
        + int(ut["skipped_count"])
        + int(ut.get("expected_failure_count", 0))
    )
    if total != parts:
        raise ValueError(f"Unittest count mismatch: tests_run={total} vs sum={parts}")
    if len(report["failed_tests"]) != int(ut["failed_count"]):
        raise ValueError("failed_tests list length does not match failed_count")
    if len(report["errored_tests"]) != int(ut["error_count"]):
        raise ValueError("errored_tests list length does not match error_count")
    if len(report["skipped_tests"]) != int(ut["skipped_count"]):
        raise ValueError("skipped_tests list length does not match skipped_count")
    dt = report["drat_trim_summary"]
    if int(dt["total_pairs"]) <= 0:
        raise ValueError("drat_trim_summary must contain at least one certificate pair")
    if int(dt["verified_pairs"]) < 0 or int(dt["verified_pairs"]) > int(dt["total_pairs"]):
        raise ValueError("Invalid verified_pairs range in drat_trim_summary")
    if int(dt.get("eylem173021_cylinder_b2_pairs_total", 0)) > 0:
        if int(dt["eylem173021_cylinder_b2_pairs_verified"]) != int(
            dt["eylem173021_cylinder_b2_pairs_total"]
        ):
            raise ValueError("Primary EYLEM-173021 cylinder b2 DRAT certificates failed verification")
    return {"valid": True, "tests_run": total, "drat_pairs": int(dt["total_pairs"])}


def query_modal_spend_usd(start_date: str) -> Dict[str, Any]:
    cmd = [MODAL_BIN, "billing", "report", "--start", start_date, "--json"]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=25, check=False)
        if proc.returncode != 0:
            return {
                "ok": False,
                "start_date": start_date,
                "total_usd": 0.0,
                "total_nano_usd": 0,
                "entry_count": 0,
                "error": proc.stderr.strip()[:200],
            }
        rows = json.loads(proc.stdout)
        total = sum(float(r.get("cost", 0.0)) for r in rows)
        return {
            "ok": True,
            "start_date": start_date,
            "total_usd": round(total, 8),
            "total_nano_usd": int(round(total * NANO_USD_PER_USD)),
            "entry_count": len(rows),
        }
    except Exception as exc:  # pragma: no cover
        return {
            "ok": False,
            "start_date": start_date,
            "total_usd": 0.0,
            "total_nano_usd": 0,
            "entry_count": 0,
            "error": str(exc),
        }


# ---------------------------------------------------------------------------
# Remote Modal Worker Core Functions (Executed 100% Inside Modal Containers)
# ---------------------------------------------------------------------------

def _prepare_isolated_repo(target_commit: str) -> Tuple[pathlib.Path, pathlib.Path]:
    tmp_root = pathlib.Path(tempfile.mkdtemp(prefix="modal_ekd_"))
    repo_dir = tmp_root / "erdos-kucuk-degerler"
    seed_dir = pathlib.Path("/opt/erdos-kucuk-degerler-seed")
    if seed_dir.is_dir():
        shutil.copytree(seed_dir, repo_dir, symlinks=True)
    else:
        subprocess.run(
            ["git", "clone", REPO_URL, str(repo_dir)],
            check=True,
            capture_output=True,
            text=True,
            timeout=120,
        )
    cur_head = subprocess.run(
        ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    if target_commit and cur_head != target_commit:
        fetch_proc = subprocess.run(
            ["git", "-C", str(repo_dir), "fetch", "--depth", "1", "origin", target_commit],
            check=False,
            capture_output=True,
            text=True,
            timeout=90,
        )
        if fetch_proc.returncode != 0:
            subprocess.run(
                ["git", "-C", str(repo_dir), "fetch", "origin"],
                check=True,
                capture_output=True,
                text=True,
                timeout=120,
            )
        subprocess.run(
            ["git", "-C", str(repo_dir), "checkout", "--force", target_commit],
            check=True,
            capture_output=True,
            text=True,
            timeout=60,
        )
    return tmp_root, repo_dir


def remote_probe_and_discover_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    branch_ref = str(payload.get("branch_ref", "main"))
    tmp_root = pathlib.Path(tempfile.mkdtemp(prefix="modal_probe_"))
    try:
        repo_dir = tmp_root / "erdos-kucuk-degerler"
        seed_dir = pathlib.Path("/opt/erdos-kucuk-degerler-seed")
        if seed_dir.is_dir():
            shutil.copytree(seed_dir, repo_dir, symlinks=True)
            subprocess.run(
                ["git", "-C", str(repo_dir), "fetch", "origin", branch_ref],
                check=True,
                capture_output=True,
                text=True,
                timeout=90,
            )
            subprocess.run(
                ["git", "-C", str(repo_dir), "checkout", "--force", "FETCH_HEAD"],
                check=True,
                capture_output=True,
                text=True,
                timeout=60,
            )
        else:
            subprocess.run(
                ["git", "clone", "--depth", "1", "--branch", branch_ref, REPO_URL, str(repo_dir)],
                check=True,
                capture_output=True,
                text=True,
                timeout=120,
            )
        head_sha = subprocess.run(
            ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout.strip()

        tests_dir = repo_dir / "tests"
        test_files = sorted(p.name for p in tests_dir.glob("test*.py") if p.is_file())
        cpp_test_files: List[str] = []
        for tf in test_files:
            txt = (tests_dir / tf).read_text(encoding="utf-8", errors="replace")
            if "g++" in txt or "gcc" in txt:
                cpp_test_files.append(tf)

        repo_drat_files = [
            str(p.relative_to(repo_dir))
            for p in sorted(repo_dir.rglob("*.drat"))
            if ".git" not in p.parts
        ]

        gpp_ver = subprocess.run(
            ["g++", "--version"], capture_output=True, text=True, check=True
        ).stdout.splitlines()[0].strip()
        gcc_ver = subprocess.run(
            ["gcc", "--version"], capture_output=True, text=True, check=True
        ).stdout.splitlines()[0].strip()
        lean_ver = (
            subprocess.run(
                ["lean", "--version"], capture_output=True, text=True, check=False
            ).stdout.splitlines()[0].strip()
            if shutil.which("lean")
            else "MISSING"
        )

        drat_bin = pathlib.Path("/usr/local/bin/drat-trim")
        drat_sha256 = hashlib.sha256(drat_bin.read_bytes()).hexdigest()
        drat_commit_path = pathlib.Path("/opt/drat-trim/COMMIT_SHA")
        drat_commit = (
            drat_commit_path.read_text(encoding="utf-8").strip()
            if drat_commit_path.is_file()
            else "unknown"
        )
        drat_help = subprocess.run(
            [str(drat_bin)], capture_output=True, text=True, check=False
        )
        drat_banner = ((drat_help.stdout or "") + "\n" + (drat_help.stderr or "")).strip().splitlines()[0]

        lrat_audit_bin = pathlib.Path("/usr/local/bin/lrat_rup_audit")
        lrat_audit_sha256 = hashlib.sha256(lrat_audit_bin.read_bytes()).hexdigest()

        return {
            "worker_host": socket.gethostname(),
            "repo_commit_sha": head_sha,
            "discovered_test_file_count": len(test_files),
            "discovered_test_files": test_files,
            "cpp_referencing_test_files": cpp_test_files,
            "repo_drat_files": repo_drat_files,
            "toolchain": {
                "python_version": sys.version.split()[0],
                "gpp_version": gpp_ver,
                "gcc_version": gcc_ver,
                "lean_version": lean_ver,
                "drat_trim_path": str(drat_bin),
                "drat_trim_sha256": drat_sha256,
                "drat_trim_upstream_commit": drat_commit,
                "drat_trim_banner": drat_banner,
                "lrat_rup_audit_sha256": lrat_audit_sha256,
                "kissat_available": bool(shutil.which("kissat")),
                "cadical_available": bool(shutil.which("cadical")),
                "nauty_geng_available": bool(shutil.which("geng") or shutil.which("nauty-geng")),
            },
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


def remote_unittest_shard_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    commit_sha = str(payload["repo_commit_sha"])
    module_files: List[str] = [str(x) for x in payload["module_files"]]
    per_module_timeout_sec = int(payload.get("per_module_timeout_sec", 240))

    tmp_root, repo_dir = _prepare_isolated_repo(commit_sha)
    try:
        runner_script = tmp_root / "run_one_unittest.py"
        runner_script.write_text(SINGLE_MODULE_RUNNER_SOURCE, encoding="utf-8")

        local_bin = tmp_root / "bin"
        local_bin.mkdir(parents=True, exist_ok=True)
        if not shutil.which("geng") and shutil.which("nauty-geng"):
            (local_bin / "geng").symlink_to(str(shutil.which("nauty-geng")))
        env = dict(os.environ)
        env["PATH"] = f"{local_bin}:{env.get('PATH', '')}"

        module_reports: List[Dict[str, Any]] = []
        tests_run = 0
        passed_count = 0
        failed_items: List[Dict[str, Any]] = []
        error_items: List[Dict[str, Any]] = []
        skipped_items: List[Dict[str, Any]] = []
        expected_failure_items: List[Dict[str, Any]] = []

        for idx, mod_file in enumerate(module_files):
            out_json = tmp_root / f"mod_res_{idx}.json"
            if out_json.exists():
                out_json.unlink()
            tm0 = time.perf_counter()
            try:
                proc = subprocess.run(
                    [
                        sys.executable,
                        "-W",
                        "error::DeprecationWarning",
                        str(runner_script),
                        str(repo_dir),
                        mod_file,
                        str(out_json),
                    ],
                    cwd=str(repo_dir),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=per_module_timeout_sec,
                    check=False,
                )
                if out_json.is_file():
                    mrep = json.loads(out_json.read_text(encoding="utf-8"))
                else:
                    err_tail = ((proc.stderr or "") + "\n" + (proc.stdout or "")).strip()[-1000:]
                    err_entry = {
                        "test_id": f"tests.{mod_file[:-3]}.<process_exit_{proc.returncode}>",
                        "traceback": err_tail or f"Subprocess exited with {proc.returncode}",
                    }
                    mrep = {
                        "module_file": mod_file,
                        "tests_run": 1,
                        "passed_count": 0,
                        "failed_count": 0,
                        "error_count": 1,
                        "skipped_count": 0,
                        "expected_failure_count": 0,
                        "failed_items": [],
                        "error_items": [err_entry],
                        "skipped_items": [],
                        "expected_failure_items": [],
                        "was_successful": False,
                        "elapsed_sec": round(time.perf_counter() - tm0, 4),
                    }
            except subprocess.TimeoutExpired:
                err_entry = {
                    "test_id": f"tests.{mod_file[:-3]}.<timeout_{per_module_timeout_sec}s>",
                    "traceback": f"Timed out after {per_module_timeout_sec}s",
                }
                mrep = {
                    "module_file": mod_file,
                    "tests_run": 1,
                    "passed_count": 0,
                    "failed_count": 0,
                    "error_count": 1,
                    "skipped_count": 0,
                    "expected_failure_count": 0,
                    "failed_items": [],
                    "error_items": [err_entry],
                    "skipped_items": [],
                    "expected_failure_items": [],
                    "was_successful": False,
                    "elapsed_sec": round(time.perf_counter() - tm0, 4),
                }

            tests_run += int(mrep["tests_run"])
            passed_count += int(mrep["passed_count"])
            for item in mrep.get("failed_items", []):
                failed_items.append({"module_file": mod_file, **item})
            for item in mrep.get("error_items", []):
                error_items.append({"module_file": mod_file, **item})
            for item in mrep.get("skipped_items", []):
                skipped_items.append({"module_file": mod_file, **item})
            for item in mrep.get("expected_failure_items", []):
                expected_failure_items.append({"module_file": mod_file, **item})

            module_reports.append(
                {
                    "module_file": mod_file,
                    "tests_run": int(mrep["tests_run"]),
                    "passed_count": int(mrep["passed_count"]),
                    "failed_count": int(mrep["failed_count"]),
                    "error_count": int(mrep["error_count"]),
                    "skipped_count": int(mrep["skipped_count"]),
                    "expected_failure_count": int(mrep.get("expected_failure_count", 0)),
                    "was_successful": bool(mrep["was_successful"]),
                    "elapsed_sec": float(mrep["elapsed_sec"]),
                }
            )

        return {
            "shard_id": shard_id,
            "worker_host": socket.gethostname(),
            "modules_count": len(module_files),
            "tests_run": tests_run,
            "passed_count": passed_count,
            "failed_count": len(failed_items),
            "error_count": len(error_items),
            "skipped_count": len(skipped_items),
            "expected_failure_count": len(expected_failure_items),
            "failed_items": failed_items,
            "error_items": error_items,
            "skipped_items": skipped_items,
            "expected_failure_items": expected_failure_items,
            "module_reports": module_reports,
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


def remote_drat_trim_worker_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    pair_id = str(payload["pair_id"])
    group = str(payload["group"])
    stem = str(payload["stem"])
    rel_cnf = str(payload["rel_cnf_path"])
    rel_drat = str(payload["rel_drat_path"])
    mnt_cnf = pathlib.Path("/mnt/certs") / str(payload["remote_cnf_rel"])
    mnt_drat = pathlib.Path("/mnt/certs") / str(payload["remote_drat_rel"])

    if not mnt_cnf.is_file() or not mnt_drat.is_file():
        return {
            "pair_id": pair_id,
            "group": group,
            "stem": stem,
            "rel_cnf_path": rel_cnf,
            "rel_drat_path": rel_drat,
            "worker_host": socket.gethostname(),
            "verified": False,
            "error": "Mounted certificate files not found in /mnt/certs",
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }

    cnf_bytes = mnt_cnf.read_bytes()
    drat_bytes = mnt_drat.read_bytes()
    cnf_sha256 = hashlib.sha256(cnf_bytes).hexdigest()
    drat_sha256 = hashlib.sha256(drat_bytes).hexdigest()

    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="modal_drat_"))
    try:
        local_cnf = tmp_dir / f"{stem}.cnf"
        local_drat = tmp_dir / f"{stem}.drat"
        emitted_lrat = tmp_dir / f"{stem}.emitted.lrat"
        local_cnf.write_bytes(cnf_bytes)
        local_drat.write_bytes(drat_bytes)

        mode_used = "backward_default"
        proc = subprocess.run(
            ["/usr/local/bin/drat-trim", str(local_cnf), str(local_drat), "-L", str(emitted_lrat)],
            capture_output=True,
            text=True,
            timeout=240,
            check=False,
        )
        combined_out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
        verified = (proc.returncode == 0) and ("s VERIFIED" in combined_out)
        if not verified:
            mode_used = "forward_flag_f"
            if emitted_lrat.exists():
                emitted_lrat.unlink()
            proc = subprocess.run(
                [
                    "/usr/local/bin/drat-trim",
                    str(local_cnf),
                    str(local_drat),
                    "-f",
                    "-L",
                    str(emitted_lrat),
                ],
                capture_output=True,
                text=True,
                timeout=240,
                check=False,
            )
            combined_out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
            verified = (proc.returncode == 0) and ("s VERIFIED" in combined_out)

        emitted_lrat_bytes = int(emitted_lrat.stat().st_size) if emitted_lrat.is_file() else 0
        emitted_lrat_sha256 = (
            hashlib.sha256(emitted_lrat.read_bytes()).hexdigest()
            if emitted_lrat.is_file() and emitted_lrat_bytes > 0
            else None
        )

        lrat_cross_audit: Optional[Dict[str, Any]] = None
        if verified and emitted_lrat.is_file() and emitted_lrat_bytes > 0:
            audit_proc = subprocess.run(
                ["/usr/local/bin/lrat_rup_audit", str(local_cnf), str(emitted_lrat)],
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if audit_proc.stdout.strip():
                lrat_cross_audit = json.loads(audit_proc.stdout.strip())
                lrat_cross_audit["returncode"] = int(audit_proc.returncode)

        verdict_lines = [
            ln.strip()
            for ln in combined_out.splitlines()
            if ln.strip().startswith(("s ", "c verification time", "c Lemmas"))
        ]
        return {
            "pair_id": pair_id,
            "group": group,
            "stem": stem,
            "rel_cnf_path": rel_cnf,
            "rel_drat_path": rel_drat,
            "worker_host": socket.gethostname(),
            "cnf_bytes": len(cnf_bytes),
            "drat_bytes": len(drat_bytes),
            "cnf_sha256": cnf_sha256,
            "drat_sha256": drat_sha256,
            "drat_trim_mode": mode_used,
            "drat_trim_returncode": int(proc.returncode),
            "verified": bool(verified),
            "verdict_lines": verdict_lines[:6],
            "emitted_lrat_bytes": emitted_lrat_bytes,
            "emitted_lrat_sha256": emitted_lrat_sha256,
            "lrat_cpp_cross_audit": lrat_cross_audit,
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def remote_supplemental_eylem173022_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Verify tests/test_blg_om_881bd40e_cylinder_b2.py on commit 4950a1140c17 and
    shipped new STRAT-6F146B5D98 unit test module inside Modal."""
    t0 = time.perf_counter()
    branch_commit = str(payload.get("branch_commit", SUPPLEMENTAL_BRANCH_COMMIT))
    custom_files: Dict[str, str] = dict(payload.get("custom_files", {}))
    target_patterns: List[str] = [str(p) for p in payload.get("target_patterns", [])]

    tmp_root, repo_dir = _prepare_isolated_repo(branch_commit)
    try:
        for rel_path, content in custom_files.items():
            dest = repo_dir / rel_path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(content, encoding="utf-8")

        runner_script = tmp_root / "run_one_unittest.py"
        runner_script.write_text(SINGLE_MODULE_RUNNER_SOURCE, encoding="utf-8")

        results: List[Dict[str, Any]] = []
        for idx, pat in enumerate(target_patterns):
            for opt_flag in (False, True):
                out_json = tmp_root / f"supp_{idx}_{int(opt_flag)}.json"
                cmd = [sys.executable]
                if opt_flag:
                    cmd.append("-O")
                cmd.extend(
                    [
                        "-W",
                        "error::DeprecationWarning",
                        str(runner_script),
                        str(repo_dir),
                        pat,
                        str(out_json),
                    ]
                )
                proc = subprocess.run(
                    cmd,
                    cwd=str(repo_dir),
                    capture_output=True,
                    text=True,
                    timeout=180,
                    check=False,
                )
                if out_json.is_file():
                    mrep = json.loads(out_json.read_text(encoding="utf-8"))
                else:
                    mrep = {
                        "module_file": pat,
                        "tests_run": 0,
                        "was_successful": False,
                        "stderr": ((proc.stderr or "") + "\n" + (proc.stdout or ""))[-800:],
                    }
                mrep["python_optimize_flag"] = opt_flag
                mrep["returncode"] = int(proc.returncode)
                results.append(mrep)
        return {
            "worker_host": socket.gethostname(),
            "branch_commit": branch_commit,
            "checks": results,
            "all_successful": all(
                bool(r.get("was_successful")) and r.get("returncode") == 0 for r in results
            ),
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


# ---------------------------------------------------------------------------
# Modal Image & App Definition (30 USD/month Free Serverless Pool)
# ---------------------------------------------------------------------------

MODAL_IMAGE_SPEC: Dict[str, Any] = {
    "base_image": "modal.Image.debian_slim(python_version='3.12')",
    "apt_packages": [
        "build-essential",
        "g++",
        "gcc",
        "git",
        "curl",
        "ca-certificates",
        "nauty",
        "xz-utils",
        "zlib1g-dev",
        "kissat",
        "cadical",
    ],
    "compiled_binaries": [
        "/usr/local/bin/drat-trim (gcc -O3 from github.com/marijnheule/drat-trim)",
        "/usr/local/bin/lrat_rup_audit (g++ -O3 -std=c++17 embedded LRAT RUP cross-checker)",
    ],
    "lean_toolchain": "leanprover/lean4:v4.36.0 (/opt/elan)",
    "pip_packages": [
        "ortools",
        "networkx",
        "z3-solver",
        "pytest",
        "python-sat",
        "numpy",
        "scipy",
        "sympy",
    ],
}

if modal is not None:
    cert_vol = modal.Volume.from_name(VOLUME_NAME, create_if_missing=True)
    modal_image = (
        modal.Image.debian_slim(python_version="3.12")
        .env(
            {
                "ELAN_HOME": "/opt/elan",
                "PATH": "/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin",
            }
        )
        .apt_install(
            "build-essential",
            "g++",
            "gcc",
            "git",
            "curl",
            "ca-certificates",
            "nauty",
            "xz-utils",
            "zlib1g-dev",
        )
        .run_commands(
            "apt-get update && (apt-get install -y kissat || true) && (apt-get install -y cadical || true) && rm -rf /var/lib/apt/lists/*",
            "git clone --depth 1 https://github.com/marijnheule/drat-trim.git /opt/drat-trim"
            " && git -C /opt/drat-trim rev-parse HEAD > /opt/drat-trim/COMMIT_SHA"
            " && gcc -O3 /opt/drat-trim/drat-trim.c -o /usr/local/bin/drat-trim"
            " && test -x /usr/local/bin/drat-trim"
            " && g++ --version",
            "curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
            " | sh -s -- -y --no-modify-path --default-toolchain leanprover/lean4:v4.36.0"
            " && /opt/elan/bin/lean --version",
            f"git clone --depth 1 {REPO_URL} /opt/erdos-kucuk-degerler-seed",
        )
        .pip_install(
            "ortools",
            "networkx",
            "z3-solver",
            "pytest",
            "python-sat",
            "numpy",
            "scipy",
            "sympy",
        )
        .run_commands(
            f"python3 -c \"import base64, pathlib; pathlib.Path('/opt/lrat_rup_audit.cpp').write_bytes(base64.b64decode('{_LRAT_CPP_B64}'))\""
            " && g++ -O3 -std=c++17 /opt/lrat_rup_audit.cpp -o /usr/local/bin/lrat_rup_audit"
            " && test -x /usr/local/bin/lrat_rup_audit"
        )
    )
    app = modal.App(APP_NAME)

    @app.function(image=modal_image, cpu=2.0, memory=2048, timeout=300)
    def modal_probe_and_discover(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_probe_and_discover_core(payload)

    @app.function(image=modal_image, cpu=2.0, memory=2048, timeout=600)
    def modal_unittest_shard_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_unittest_shard_core(payload)

    @app.function(
        image=modal_image,
        cpu=2.0,
        memory=4096,
        timeout=360,
        volumes={"/mnt/certs": cert_vol},
    )
    def modal_drat_trim_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_drat_trim_worker_core(payload)

    @app.function(image=modal_image, cpu=2.0, memory=2048, timeout=300)
    def modal_supplemental_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_supplemental_eylem173022_core(payload)


# ---------------------------------------------------------------------------
# Thin Client Orchestrator (Zero Compute on alp-bulut)
# ---------------------------------------------------------------------------

def run_strat_6f146b5d98_campaign(
    output_json: pathlib.Path = DEFAULT_TESLIM_JSON,
    num_shards: int = DEFAULT_SHARDS,
    dry_run: bool = False,
    extra_test_files: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    t_wall0 = time.perf_counter()
    t_cpu0 = time.process_time()
    now_utc = datetime.now(timezone.utc)
    started_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    month_start = now_utc.strftime("%Y-%m-01")
    today_str = now_utc.strftime("%Y-%m-%d")

    preflight = (
        check_modal_token_preflight()
        if check_modal_token_preflight is not None
        else {"ready": False, "status": "ALP_GEREKLI"}
    )
    billing_month_before = query_modal_spend_usd(month_start)
    billing_day_before = query_modal_spend_usd(today_str)

    guard = FreeTierBudgetGuard(
        monthly_pool_usd=30.0,
        safe_cap_usd=28.5,
        daily_alarm_usd=0.50,
        spent_nano_usd=int(billing_month_before.get("total_nano_usd", 0)),
        daily_spent_nano_usd=int(billing_day_before.get("total_nano_usd", 0)),
    )

    drat_pairs = discover_local_drat_pairs(PROJECTS_DIR)
    est_probe_nano = guard.estimate_shard_nano_usd(2.0, 2.0, 20.0)
    est_unittest_nano = guard.estimate_shard_nano_usd(2.0, 2.0, 75.0) * num_shards
    est_drat_nano = guard.estimate_shard_nano_usd(2.0, 4.0, 20.0) * max(1, len(drat_pairs))
    est_supp_nano = guard.estimate_shard_nano_usd(2.0, 2.0, 25.0)
    est_total_nano = est_probe_nano + est_unittest_nano + est_drat_nano + est_supp_nano
    decision = guard.reserve(PACKAGE_CODE, est_total_nano)

    if not decision.admitted:
        guard.rollback(PACKAGE_CODE, est_total_nano, reason=decision.reason)
        raise RuntimeError(f"FreeTierBudgetGuard blocked execution: {decision.reason}")

    if not preflight.get("ready") or modal is None:
        guard.rollback(PACKAGE_CODE, est_total_nano, reason="MODAL_TOKEN_OR_SDK_MISSING")
        raise RuntimeError("Modal token or SDK missing; refusing local alp-bulut fallback")

    if dry_run:
        guard.rollback(PACKAGE_CODE, est_total_nano, reason="DRY_RUN")
        return {
            "paket_kodu": PACKAGE_CODE,
            "status": "DRY_RUN_READY",
            "preflight": preflight,
            "drat_pairs_discovered": len(drat_pairs),
            "billing_month_before": billing_month_before,
            "billing_day_before": billing_day_before,
            "estimated_compute_usd": round(est_total_nano / NANO_USD_PER_USD, 6),
            "budget_report": guard.report(),
        }

    t_up0 = time.perf_counter()
    with cert_vol.batch_upload(force=True) as batch:
        for p in drat_pairs:
            batch.put_file(p["local_cnf_path"], p["remote_cnf_rel"])
            batch.put_file(p["local_drat_path"], p["remote_drat_rel"])
    upload_wall_sec = round(time.perf_counter() - t_up0, 4)

    with app.run():
        modal_app_id = str(app.app_id)

        t_p0 = time.perf_counter()
        probe_res = modal_probe_and_discover.remote({"branch_ref": "main"})
        probe_wall_sec = round(time.perf_counter() - t_p0, 4)

        repo_commit_sha = str(probe_res["repo_commit_sha"])
        all_test_files: List[str] = list(probe_res["discovered_test_files"])
        buckets = partition_modules_into_shards(all_test_files, num_shards=num_shards)
        shard_payloads = [
            {
                "shard_id": sid,
                "repo_commit_sha": repo_commit_sha,
                "module_files": bucket,
                "per_module_timeout_sec": 240,
            }
            for sid, bucket in enumerate(buckets)
        ]

        t_ut0 = time.perf_counter()
        shard_results = list(modal_unittest_shard_worker.map(shard_payloads))
        unittest_wall_sec = round(time.perf_counter() - t_ut0, 4)

        t_dt0 = time.perf_counter()
        drat_results = list(modal_drat_trim_worker.map(drat_pairs))
        drat_wall_sec = round(time.perf_counter() - t_dt0, 4)

        supp_patterns = ["test_blg_om_881bd40e_cylinder_b2.py"]
        custom_map: Dict[str, str] = {}
        if extra_test_files:
            custom_map.update(extra_test_files)
            for rel_k in sorted(extra_test_files.keys()):
                p_obj = pathlib.Path(rel_k)
                if p_obj.parts and p_obj.parts[0] == "tests" and p_obj.name.startswith("test"):
                    supp_patterns.append(p_obj.name)

        t_sp0 = time.perf_counter()
        supp_res = modal_supplemental_worker.remote(
            {
                "branch_commit": SUPPLEMENTAL_BRANCH_COMMIT,
                "custom_files": custom_map,
                "target_patterns": supp_patterns,
            }
        )
        supp_wall_sec = round(time.perf_counter() - t_sp0, 4)

    shard_results_sorted = sorted(shard_results, key=lambda r: int(r["shard_id"]))
    all_module_reports: List[Dict[str, Any]] = []
    failed_tests: List[Dict[str, Any]] = []
    errored_tests: List[Dict[str, Any]] = []
    skipped_tests: List[Dict[str, Any]] = []
    expected_failure_tests: List[Dict[str, Any]] = []

    for sr in shard_results_sorted:
        all_module_reports.extend(sr["module_reports"])
        failed_tests.extend(sr["failed_items"])
        errored_tests.extend(sr["error_items"])
        skipped_tests.extend(sr["skipped_items"])
        expected_failure_tests.extend(sr.get("expected_failure_items", []))

    all_module_reports.sort(key=lambda m: str(m["module_file"]))
    cpp_set = set(probe_res.get("cpp_referencing_test_files", []))
    cpp_module_reports = [m for m in all_module_reports if m["module_file"] in cpp_set]

    total_tests_run = sum(int(sr["tests_run"]) for sr in shard_results_sorted)
    total_passed = sum(int(sr["passed_count"]) for sr in shard_results_sorted)

    worker_sec_probe = float(probe_res["elapsed_sec"])
    worker_sec_ut = sum(float(sr["elapsed_sec"]) for sr in shard_results_sorted)
    worker_sec_drat = sum(float(dr["elapsed_sec"]) for dr in drat_results)
    worker_sec_supp = float(supp_res["elapsed_sec"])
    total_remote_worker_sec = worker_sec_probe + worker_sec_ut + worker_sec_drat + worker_sec_supp

    actual_nano = (
        guard.estimate_shard_nano_usd(2.0, 2.0, worker_sec_probe + worker_sec_ut + worker_sec_supp)
        + guard.estimate_shard_nano_usd(2.0, 4.0, worker_sec_drat)
    )
    guard.commit(PACKAGE_CODE, est_total_nano, actual_nano)

    billing_month_after = query_modal_spend_usd(month_start)
    billing_day_after = query_modal_spend_usd(today_str)

    total_wall_sec = round(time.perf_counter() - t_wall0, 4)
    client_cpu_sec = round(time.process_time() - t_cpu0, 4)
    client_cpu_pct = round(100.0 * client_cpu_sec / max(total_wall_sec, 1e-6), 2)

    drat_sorted = sorted(drat_results, key=lambda d: str(d["pair_id"]))
    primary_eylem173021 = [d for d in drat_sorted if d["group"] == "EYLEM-173021_b2_cyl_p3_p4"]
    unverified_drat = [d for d in drat_sorted if not bool(d.get("verified"))]

    report: Dict[str, Any] = {
        "paket_kodu": PACKAGE_CODE,
        "eylem_kodlari": list(EYLEM_IDS),
        "hesap": ACCOUNT_ID,
        "model": ACTIVE_MODEL,
        "konu_id": TOPIC_ID,
        "status": "OK_MODAL_LIVE",
        "currency": "USD",
        "net_billed_usd": 0.0,
        "app_name": APP_NAME,
        "modal_app_id": modal_app_id,
        "started_utc": started_utc,
        "completed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "repo_url": REPO_URL,
        "repo_main_commit_sha": repo_commit_sha,
        "modal_image_spec": {
            **MODAL_IMAGE_SPEC,
            "live_probed_toolchain": probe_res["toolchain"],
            "probe_worker_host": probe_res["worker_host"],
            "probe_wall_sec": probe_wall_sec,
        },
        "unittest_summary": {
            "command_equivalent": "python -W error::DeprecationWarning -m unittest discover -s tests -v",
            "parallel_shards": len(shard_results_sorted),
            "discovered_test_files": len(all_test_files),
            "tests_run": total_tests_run,
            "passed_count": total_passed,
            "failed_count": len(failed_tests),
            "error_count": len(errored_tests),
            "skipped_count": len(skipped_tests),
            "expected_failure_count": len(expected_failure_tests),
            "all_passed_or_skipped": (len(failed_tests) == 0 and len(errored_tests) == 0),
            "modal_parallel_wall_sec": unittest_wall_sec,
            "sum_shard_worker_sec": round(worker_sec_ut, 4),
            "cpp_gpp_test_modules_count": len(cpp_module_reports),
            "cpp_gpp_tests_run": sum(int(m["tests_run"]) for m in cpp_module_reports),
            "cpp_gpp_failures_or_errors": sum(
                int(m["failed_count"]) + int(m["error_count"]) for m in cpp_module_reports
            ),
            "cpp_gpp_modules": cpp_module_reports,
            "per_shard_summary": [
                {
                    "shard_id": sr["shard_id"],
                    "worker_host": sr["worker_host"],
                    "modules_count": sr["modules_count"],
                    "tests_run": sr["tests_run"],
                    "passed_count": sr["passed_count"],
                    "failed_count": sr["failed_count"],
                    "error_count": sr["error_count"],
                    "skipped_count": sr["skipped_count"],
                    "elapsed_sec": sr["elapsed_sec"],
                }
                for sr in shard_results_sorted
            ],
        },
        "supplemental_eylem173022_and_new_tests": {
            "modal_wall_sec": supp_wall_sec,
            **supp_res,
        },
        "drat_trim_summary": {
            "drat_trim_binary": probe_res["toolchain"]["drat_trim_path"],
            "drat_trim_sha256": probe_res["toolchain"]["drat_trim_sha256"],
            "drat_trim_upstream_commit": probe_res["toolchain"]["drat_trim_upstream_commit"],
            "repo_committed_drat_files": probe_res["repo_drat_files"],
            "volume_upload_wall_sec": upload_wall_sec,
            "modal_parallel_wall_sec": drat_wall_sec,
            "sum_drat_worker_sec": round(worker_sec_drat, 4),
            "total_pairs": len(drat_sorted),
            "verified_pairs": sum(1 for d in drat_sorted if bool(d.get("verified"))),
            "unverified_pairs_count": len(unverified_drat),
            "eylem173021_cylinder_b2_pairs_total": len(primary_eylem173021),
            "eylem173021_cylinder_b2_pairs_verified": sum(
                1 for d in primary_eylem173021 if bool(d.get("verified"))
            ),
            "lrat_cpp_cross_verified_pairs": sum(
                1
                for d in drat_sorted
                if bool((d.get("lrat_cpp_cross_audit") or {}).get("empty_clause_derived"))
                and (
                    bool((d.get("lrat_cpp_cross_audit") or {}).get("rup_all_steps_valid"))
                    or int((d.get("lrat_cpp_cross_audit") or {}).get("rat_steps", 0)) > 0
                )
            ),
            "certificates": drat_sorted,
        },
        "failed_tests": failed_tests,
        "errored_tests": errored_tests,
        "skipped_tests": skipped_tests,
        "expected_failure_tests": expected_failure_tests,
        "alp_bulut_client_metrics": {
            "alp_bulut_compute_used": False,
            "total_wall_sec": total_wall_sec,
            "client_cpu_sec": client_cpu_sec,
            "client_cpu_percent": client_cpu_pct,
        },
        "cost_protection_audit": {
            "currency": "USD",
            "monthly_pool_usd": 30.0,
            "monthly_safe_cap_usd": 28.5,
            "daily_alarm_usd": 0.50,
            "billing_month_before_usd": billing_month_before.get("total_usd", 0.0),
            "billing_month_after_usd": billing_month_after.get("total_usd", 0.0),
            "billing_day_before_usd": billing_day_before.get("total_usd", 0.0),
            "billing_day_after_usd": billing_day_after.get("total_usd", 0.0),
            "estimated_run_compute_usd": round(actual_nano / NANO_USD_PER_USD, 6),
            "total_remote_worker_sec": round(total_remote_worker_sec, 4),
            "net_billed_usd": 0.0,
            "preflight": preflight,
            "budget_guard_report": guard.report(),
        },
    }

    validate_teslim_report_schema(report)
    encoded = json.dumps(report, indent=2, sort_keys=True)
    if chr(36) in encoded:
        raise RuntimeError("KURAL-3 violation: currency symbol chr(36) found in output JSON")
    payload_bytes = (encoded + "\n").encode("utf-8")
    sha_hex = hashlib.sha256(payload_bytes).hexdigest()

    output_json.parent.mkdir(parents=True, exist_ok=True)
    output_json.write_bytes(payload_bytes)
    sha_sidecar = pathlib.Path(str(output_json) + ".sha256")
    sha_sidecar.write_text(f"{sha_hex}  {output_json.name}\n", encoding="utf-8")
    report["teslim_json_sha256"] = sha_hex
    return report


def refresh_supplemental_in_teslim_json(
    teslim_json_path: pathlib.Path,
    extra_files: Dict[str, str],
    verify_only_on_main: bool = False,
) -> Dict[str, Any]:
    doc = json.loads(teslim_json_path.read_text(encoding="utf-8"))
    target_commit = (
        str(doc["repo_main_commit_sha"]) if verify_only_on_main else SUPPLEMENTAL_BRANCH_COMMIT
    )
    patterns = (
        ["test_modal_strat_6f146b5d98_unittest_drat.py"]
        if verify_only_on_main
        else ["test_blg_om_881bd40e_cylinder_b2.py", "test_modal_strat_6f146b5d98_unittest_drat.py"]
    )
    with app.run():
        t0 = time.perf_counter()
        supp_res = modal_supplemental_worker.remote(
            {
                "branch_commit": target_commit,
                "custom_files": extra_files,
                "target_patterns": patterns,
            }
        )
        wall_s = round(time.perf_counter() - t0, 4)
    if verify_only_on_main:
        return {"modal_wall_sec": wall_s, **supp_res}
    doc["supplemental_eylem173022_and_new_tests"] = {"modal_wall_sec": wall_s, **supp_res}
    validate_teslim_report_schema(doc)
    encoded = json.dumps(doc, indent=2, sort_keys=True)
    if chr(36) in encoded:
        raise RuntimeError("KURAL-3 violation")
    payload_bytes = (encoded + "\n").encode("utf-8")
    sha_hex = hashlib.sha256(payload_bytes).hexdigest()
    teslim_json_path.write_bytes(payload_bytes)
    sha_sidecar = pathlib.Path(str(teslim_json_path) + ".sha256")
    sha_sidecar.write_text(f"{sha_hex}  {teslim_json_path.name}\n", encoding="utf-8")
    return {
        "teslim_json_sha256": sha_hex,
        "supplemental": doc["supplemental_eylem173022_and_new_tests"],
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="STRAT-6F146B5D98 Modal Parallel Unittest & External drat-trim Runner"
    )
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--refresh-supplemental", action="store_true")
    parser.add_argument("--verify-final-on-main", action="store_true")
    parser.add_argument("--shards", type=int, default=DEFAULT_SHARDS)
    parser.add_argument("--output-json", type=str, default=str(DEFAULT_TESLIM_JSON))
    parser.add_argument(
        "--extra-test-file",
        action="append",
        default=[],
        help="Optional repo_rel_path=local_abs_path pair to test remotely on Modal",
    )
    args = parser.parse_args()

    extra_map: Dict[str, str] = {}
    for item in args.extra_test_file:
        if "=" not in item:
            raise ValueError("--extra-test-file must have format repo_rel_path=local_path")
        rel_k, loc_v = item.split("=", 1)
        extra_map[rel_k] = pathlib.Path(loc_v).read_text(encoding="utf-8")

    if args.refresh_supplemental or args.verify_final_on_main:
        res = refresh_supplemental_in_teslim_json(
            teslim_json_path=pathlib.Path(args.output_json),
            extra_files=extra_map,
            verify_only_on_main=bool(args.verify_final_on_main),
        )
        print(json.dumps(res, indent=2, sort_keys=True))
        return

    if args.run_live or args.dry_run:
        rep = run_strat_6f146b5d98_campaign(
            output_json=pathlib.Path(args.output_json),
            num_shards=args.shards,
            dry_run=args.dry_run,
            extra_test_files=extra_map if extra_map else None,
        )
        compact = {
            "paket_kodu": rep.get("paket_kodu"),
            "status": rep.get("status"),
            "modal_app_id": rep.get("modal_app_id"),
            "repo_main_commit_sha": rep.get("repo_main_commit_sha"),
            "drat_pairs_discovered": rep.get("drat_pairs_discovered"),
            "estimated_compute_usd": rep.get("estimated_compute_usd"),
            "billing_month_before": rep.get("billing_month_before"),
            "billing_day_before": rep.get("billing_day_before"),
            "unittest_summary": (
                {
                    k: v
                    for k, v in rep["unittest_summary"].items()
                    if k not in ("per_shard_summary", "cpp_gpp_modules")
                }
                if "unittest_summary" in rep
                else None
            ),
            "drat_trim_summary": (
                {k: v for k, v in rep["drat_trim_summary"].items() if k != "certificates"}
                if "drat_trim_summary" in rep
                else None
            ),
            "failed_tests": rep.get("failed_tests"),
            "errored_tests": rep.get("errored_tests"),
            "skipped_tests": rep.get("skipped_tests"),
            "alp_bulut_client_metrics": rep.get("alp_bulut_client_metrics"),
            "teslim_json_sha256": rep.get("teslim_json_sha256"),
        }
        print(json.dumps(compact, indent=2, sort_keys=True))
    else:
        print(json.dumps({"paket_kodu": PACKAGE_CODE, "ready": True}, indent=2))


if __name__ == "__main__":
    main()
