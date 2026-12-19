#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""EYLEM-177598 Dedicated Modal Free-Tier Parallel LPT-Sharded Unittest & Lean 4 Bypass Runner
for STRAT-A38959893C (fsporkulubu9@gmail.com / Gemini 4 Carbon / KONU-4-ONCU-ARGE-VITRIN).

Eliminates hub_sandbox_python DEADLINE_EXCEEDED (EYLEM-177598 / EYLEM-214453 / EYLEM-214471),
missing compiler/solver packages (gcc, g++, rustc, cadical, kissat, nauty, drat-trim, lean,
numpy, scipy, ortools, python-sat, z3-solver), and Errno 30 Read-only file system failures
documented in erdos-kucuk-degerler/tests/RAPOR_parcali_kosu.md by:
  1. Materializing isolated writable /tmp worktrees inside 16+ parallel Modal serverless
     containers from /opt/erdos-kucuk-degerler-seed + single-upload modal.Dict.ephemeral()
     git-blob SHA-1 delta overlays (testing both clean origin/main + STRAT-A38959893C
     publish tree AND workspace erdos-kucuk-degerler RAPOR_parcali_kosu.md suite);
  2. Scheduling all discovered test*.py modules via Longest-Processing-Time-First (LPT)
     greedy min-heap bin-packing seeded with empirical runtime weights so the 5 heavy
     >15s SAT/census modules never collide in the same shard;
  3. Running every module in an isolated subprocess with -W error::DeprecationWarning
     (plus python3 and python3 -O checks on target modules and pytest fallback when a
     module uses top-level def test_* functions without unittest.TestCase);
  4. Compiling Pure-Init Lean 4 (--trust=0 -DwarningAsError=true) modules inside the
     isolated Modal container toolchain;
  5. Enforcing LiveModalBillingHardStopGuard (30.00 USD/month free pool, 28.50 USD safe cap,
     0.90 USD daily cap, 0.00 USD net external billing) and Modal-vs-Colab non-collision.

Strict compliance: zero ASCII 36 (KURAL-3), zero ast.Assert, Trap-22 standalone_closed.
"""
from __future__ import annotations

import argparse
import base64
from datetime import datetime, timezone
import hashlib
import heapq
import importlib
import io
import json
import os
import pathlib
import resource
import shutil
import socket
import subprocess
import sys
import tarfile
import tempfile
import textwrap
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

try:
    modal = importlib.import_module("modal")
except ImportError:  # pragma: no cover
    modal = None

try:
    from budget_guard import (
        LiveModalBillingHardStopGuard,
        NANO_USD_PER_USD,
        check_modal_token_preflight,
        query_live_modal_billing_nano_usd,
    )
except ImportError:  # pragma: no cover - remote container fallback
    LiveModalBillingHardStopGuard = None  # type: ignore
    NANO_USD_PER_USD = 1_000_000_000
    check_modal_token_preflight = None  # type: ignore
    query_live_modal_billing_nano_usd = None  # type: ignore

try:
    from modal_colab_partition import (
        WorkloadDescriptor,
        verify_batch_non_collision,
    )
except ImportError:  # pragma: no cover - remote container fallback
    WorkloadDescriptor = None  # type: ignore
    verify_batch_non_collision = None  # type: ignore

PACKAGE_CODE: str = "STRAT-A38959893C"
EYLEM_ID: int = 177598
ACCOUNT_ID: str = "fsporkulubu9@gmail.com"
ACTIVE_MODEL: str = "Gemini 4 Carbon (Karbon)"
TOPIC_ID: str = "KONU-4-ONCU-ARGE-VITRIN"
APP_NAME: str = "alplab-eylem-177598-modal-lpt-unittest-bypass"
REPO_URL: str = "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler.git"
DEFAULT_SHARDS: int = 16

STRAT_A38959893C_PUBLISH_CANDIDATES: Tuple[str, ...] = (
    "formal/StratA38959893cModalTube33AndShardedSuiteSoundness.lean",
    "tools/budget_guard.py",
    "tools/modal_colab_partition.py",
    "tools/modal_colab_partition_contract.json",
    "tools/strat_a38959893c_fsporkulubu9_modal_v16.py",
    "tools/eylem_177598_modal_unittest_bypass_runner.py",
    "notebooks/modal_shannon_c7_5_ve_ramsey_r3_10_v16_fsporkulubu9.ipynb",
    "tests/test_strat_a38959893c_modal_v16_and_eylem177598.py",
    "data/verified_witnesses/strat_a38959893c_fsporkulubu9_modal_v16.json",
    "data/verified_witnesses/strat_a38959893c_fsporkulubu9_modal_v16.json.sha256",
    "data/verified_witnesses/strat_a38959893c_eylem177598_modal_unittest_report.json",
    "data/verified_witnesses/strat_a38959893c_eylem177598_modal_unittest_report.json.sha256",
    "unverified/STRAT-A38959893C/strat_a38959893c_unverified_targets.json",
    "unverified/STRAT-A38959893C/strat_a38959893c_unverified_targets.json.sha256",
)

# Empirical runtime weights (seconds) from RAPOR_parcali_kosu.md so heavy SAT/census modules never collide
EMPIRICAL_HEAVY_TEST_WEIGHTS: Dict[str, float] = {
    "test_e20911_cadical_n17.py": 32.0,
    "test_k10_geodetic_chord_absorbing_n26.py": 28.0,
    "test_k10_geodetic_chord_carbon_coi0_n21.py": 25.0,
    "test_k10_xor_prime_hamiltonian_carbon_coi0.py": 25.0,
    "test_zarankiewicz_14x20_w132_asym_cube_lrat.py": 24.0,
    "test_erdos272_m5_independent_milp_cpsat.py": 14.0,
    "test_mta442_cube_conquer_cpsat_milp_unsat.py": 12.0,
    "test_strat_eb38622969_shannon_ramsey_v22.py": 10.0,
    "test_k10_pb186_paley_hall_zquad.py": 8.0,
    "test_zar14x20_w136_row_johnson_and_z11x19.py": 8.0,
    "test_strat_a38959893c_modal_v16_and_eylem177598.py": 6.0,
}

RAPOR_20_HUB_SANDBOX_FAILURES: Tuple[str, ...] = (
    "test_e20911_cadical_n17.py",
    "test_k10_geodetic_chord_absorbing_n26.py",
    "test_k10_geodetic_chord_carbon_coi0_n21.py",
    "test_k10_xor_prime_hamiltonian_carbon_coi0.py",
    "test_zarankiewicz_14x20_w132_asym_cube_lrat.py",
    "test_bitemporal_sheaf_morse_and_procrustes.py",
    "test_carbon_naples_05056_bivariate.py",
    "test_e272_colab_build_strat_ca6a88a757.py",
    "test_erdos272_bosluk123_modal_sat_runner.py",
    "test_erdos272_eylem64949_12040350_h4_complete.py",
    "test_erdos810_m12_cpsat_nauty_bound.py",
    "test_erdos_1073_cpsat_tabu_verifier.py",
    "test_erdos_oeis10_p805_20261209.py",
    "test_gp_n2_optimal_pebbling_strat_cd167f42ee.py",
    "test_konu10_hypermem_sos_toulouse.py",
    "test_konu12_cn3_transfer_pareto_sla.py",
    "test_konu12_cn7_w1753_exact_crt_spectrum.py",
    "test_konu3_lean4checker_replay_audit.py",
    "test_zar14x20_w135_open19_closure_20261207.py",
    "test_zarankiewicz_k33_frontier_v2.py",
)

SINGLE_MODULE_RUNNER_SOURCE: str = r"""
import io
import json
import os
import pathlib
import subprocess
import sys
import time
import traceback
import unittest


def _short_tb(err) -> str:
    lines = traceback.format_exception(*err)
    text = "".join(lines).strip()
    return text[-1200:] if len(text) > 1200 else text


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
    allow_pytest_fallback = (sys.argv[4] == "1") if len(sys.argv) > 4 else True
    t0 = time.perf_counter()
    os.chdir(repo_dir)
    if repo_dir not in sys.path:
        sys.path.insert(0, repo_dir)
    loader = unittest.TestLoader()
    suite = loader.discover("tests", pattern=pattern)
    buf = io.StringIO()
    runner = unittest.TextTestRunner(stream=buf, verbosity=2, resultclass=_CapturingResult)
    res = runner.run(suite)
    runner_mode = "unittest"

    tests_run = int(res.testsRun)
    passed_ids = list(res.passed_ids)
    failed_items = list(res.failed_items)
    error_items = list(res.error_items)
    skipped_items = list(res.skipped_items)
    expected_failure_items = list(res.expected_failure_items)
    was_ok = bool(res.wasSuccessful())

    if tests_run == 0 and allow_pytest_fallback and len(error_items) == 0:
        p_py = subprocess.run(
            [sys.executable, "-m", "pytest", os.path.join("tests", pattern), "-q"],
            cwd=repo_dir,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        runner_mode = "pytest_fallback"
        if p_py.returncode == 0:
            tests_run = 1
            passed_ids = [f"pytest::{pattern}"]
            was_ok = True
        elif p_py.returncode == 5:
            tests_run = 0
            was_ok = True
        else:
            tests_run = 1
            was_ok = False
            failed_items.append(
                {
                    "test_id": f"pytest::{pattern}",
                    "traceback": ((p_py.stdout or "") + "\n" + (p_py.stderr or "")).strip()[-1000:],
                }
            )

    payload = {
        "module_file": pattern,
        "runner_mode": runner_mode,
        "tests_run": tests_run,
        "passed_count": len(passed_ids),
        "failed_count": len(failed_items),
        "error_count": len(error_items),
        "skipped_count": len(skipped_items),
        "expected_failure_count": len(expected_failure_items),
        "failed_items": failed_items,
        "error_items": error_items,
        "skipped_items": skipped_items,
        "expected_failure_items": expected_failure_items,
        "was_successful": was_ok,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }
    pathlib.Path(out_json).write_text(json.dumps(payload), encoding="utf-8")


if __name__ == "__main__":
    main()
"""


def estimate_module_lpt_weight(module_name: str, byte_size: int = 4096) -> float:
    """Estimate runtime weight in seconds for LPT greedy shard scheduling."""
    if module_name in EMPIRICAL_HEAVY_TEST_WEIGHTS:
        return float(EMPIRICAL_HEAVY_TEST_WEIGHTS[module_name])
    return round(1.0 + max(0, int(byte_size)) / 25000.0, 4)


def lpt_partition_modules_into_shards(
    modules_with_weights: Sequence[Tuple[str, float]],
    num_shards: int = DEFAULT_SHARDS,
) -> List[Dict[str, Any]]:
    """Deterministic Longest-Processing-Time-First (LPT) min-heap shard partitioner."""
    if num_shards <= 0:
        raise ValueError("num_shards must be positive")
    ordered = sorted(modules_with_weights, key=lambda item: (-float(item[1]), str(item[0])))
    k_eff = min(num_shards, max(1, len(ordered)))
    heap: List[Tuple[float, int]] = [(0.0, sid) for sid in range(k_eff)]
    heapq.heapify(heap)
    buckets: List[List[str]] = [[] for _ in range(k_eff)]
    loads: List[float] = [0.0 for _ in range(k_eff)]
    for mod_name, w in ordered:
        cur_load, sid = heapq.heappop(heap)
        buckets[sid].append(str(mod_name))
        new_load = round(cur_load + float(w), 4)
        loads[sid] = new_load
        heapq.heappush(heap, (new_load, sid))
    return [
        {
            "shard_id": sid,
            "estimated_weight_sec": loads[sid],
            "module_files": buckets[sid],
        }
        for sid in range(k_eff)
        if buckets[sid]
    ]


def build_working_tree_tar_b64(
    root_dir: pathlib.Path,
    include_rel_paths: Sequence[str],
    max_single_file_bytes: int = 8_000_000,
) -> Tuple[str, Dict[str, Any]]:
    """Pack a bounded list of relative paths into a fast level-1 base64 .tar.gz."""
    buf = io.BytesIO()
    packed_files = 0
    total_raw_bytes = 0
    skipped_large: List[str] = []

    with tarfile.open(fileobj=buf, mode="w:gz", compresslevel=1) as tf:
        for rel in sorted(set(include_rel_paths)):
            fp = root_dir / rel
            if not fp.is_file():
                continue
            sz = fp.stat().st_size
            if sz > max_single_file_bytes:
                skipped_large.append(rel)
                continue
            tf.add(str(fp), arcname=rel, recursive=False)
            packed_files += 1
            total_raw_bytes += sz

    compressed = buf.getvalue()
    return base64.b64encode(compressed).decode("ascii"), {
        "packed_files": packed_files,
        "raw_bytes": total_raw_bytes,
        "compressed_bytes": len(compressed),
        "skipped_large_files": skipped_large,
    }


def load_origin_main_tree_index(
    git_repo_dir: pathlib.Path,
) -> Tuple[str, Dict[str, Tuple[str, int]]]:
    """Return origin/main commit SHA and {rel_path: (git_blob_sha1, byte_size)} in <0.05s."""
    ref = "origin/main"
    chk = subprocess.run(
        ["git", "-C", str(git_repo_dir), "rev-parse", "--verify", ref],
        check=False,
        capture_output=True,
        text=True,
    )
    if chk.returncode != 0:
        ref = "HEAD"
    commit_sha = subprocess.run(
        ["git", "-C", str(git_repo_dir), "rev-parse", ref],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    ls_out = subprocess.run(
        ["git", "-C", str(git_repo_dir), "ls-tree", "-r", "-l", commit_sha],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    tree_map: Dict[str, Tuple[str, int]] = {}
    for line in ls_out.splitlines():
        if "\t" not in line:
            continue
        meta, rel = line.split("\t", 1)
        parts = meta.split()
        if len(parts) >= 4 and parts[1] == "blob":
            sz = int(parts[3]) if parts[3].isdigit() else 4096
            tree_map[rel] = (parts[2], sz)
    return commit_sha, tree_map


def collect_clean_publish_overlay_paths(git_repo_dir: pathlib.Path) -> List[str]:
    """Return STRAT-A38959893C publish files currently present in git_repo_dir."""
    return [rel for rel in STRAT_A38959893C_PUBLISH_CANDIDATES if (git_repo_dir / rel).is_file()]


def compute_workspace_delta_vs_origin_main(
    ws_dir: pathlib.Path,
    main_tree: Dict[str, Tuple[str, int]],
    max_single_file_bytes: int = 8_000_000,
) -> Tuple[List[str], List[str]]:
    """Compute (changed_or_added_rels_in_ws, deleted_rels_from_main) in ~0.2s via git blob SHA-1."""
    excluded_dirs = {".git", ".lake", "__pycache__", ".surumler", ".pytest_cache", ".mypy_cache"}
    ws_seen: Set[str] = set()
    diff_rels: List[str] = []
    for dirpath, dirnames, filenames in os.walk(ws_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in excluded_dirs)
        rel_dir = pathlib.Path(dirpath).relative_to(ws_dir)
        for fn in sorted(filenames):
            if fn.endswith((".pyc", ".olean", ".ilean")):
                continue
            fp = pathlib.Path(dirpath) / fn
            if not fp.is_file():
                continue
            rel = (rel_dir / fn).as_posix() if str(rel_dir) != "." else fn
            ws_seen.add(rel)
            raw = fp.read_bytes()
            if len(raw) > max_single_file_bytes:
                continue
            blob_sha1 = hashlib.sha1(f"blob {len(raw)}\0".encode("ascii") + raw).hexdigest()
            main_entry = main_tree.get(rel)
            if main_entry is None or main_entry[0] != blob_sha1:
                diff_rels.append(rel)
    deleted_rels = sorted(rel for rel in main_tree if rel not in ws_seen)
    return sorted(diff_rels), deleted_rels


# ---------------------------------------------------------------------------
# Remote Modal Worker Core Functions
# ---------------------------------------------------------------------------

def _materialize_writable_worktree(
    commit_sha: str,
    overlay_tar_b64: str,
    deleted_rel_paths: Sequence[str] = (),
) -> Tuple[pathlib.Path, pathlib.Path]:
    tmp_root = pathlib.Path(tempfile.mkdtemp(prefix="modal_eylem177598_"))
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
    if commit_sha:
        cur_head = subprocess.run(
            ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout.strip()
        if cur_head != commit_sha:
            f_proc = subprocess.run(
                ["git", "-C", str(repo_dir), "fetch", "--depth", "1", "origin", commit_sha],
                check=False,
                capture_output=True,
                text=True,
                timeout=90,
            )
            if f_proc.returncode != 0:
                subprocess.run(
                    ["git", "-C", str(repo_dir), "fetch", "origin"],
                    check=True,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
            subprocess.run(
                ["git", "-C", str(repo_dir), "checkout", "--force", commit_sha],
                check=True,
                capture_output=True,
                text=True,
                timeout=60,
            )

    for drel in deleted_rel_paths:
        dp = repo_dir / drel
        if dp.is_file() or dp.is_symlink():
            dp.unlink(missing_ok=True)

    if overlay_tar_b64:
        raw_tar = base64.b64decode(overlay_tar_b64.encode("ascii"))
        with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:gz") as tf:
            tf.extractall(path=str(repo_dir))

    return tmp_root, repo_dir


def _resolve_overlay_from_payload(payload: Dict[str, Any]) -> Tuple[str, List[str]]:
    direct_b64 = str(payload.get("overlay_tar_b64", ""))
    deleted = [str(x) for x in payload.get("deleted_rel_paths", [])]
    store = payload.get("overlay_store")
    store_key = str(payload.get("overlay_key", ""))
    if store is not None and store_key:
        bundle = store[store_key]
        return str(bundle.get("tar_b64", "")), [str(x) for x in bundle.get("deleted_rel_paths", [])]
    return direct_b64, deleted


def remote_lean_and_toolchain_verify_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    lean_files: Dict[str, str] = dict(payload.get("lean_files", {}))
    extra_opt_tests: List[str] = [str(x) for x in payload.get("extra_opt_tests", [])]
    commit_sha = str(payload.get("commit_sha", ""))
    overlay_b64, deleted_rels = _resolve_overlay_from_payload(payload)

    tmp_root, repo_dir = _materialize_writable_worktree(commit_sha, overlay_b64, deleted_rels)
    try:
        toolchain = {
            "python_version": sys.version.split()[0],
            "gcc_version": subprocess.run(["gcc", "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0].strip(),
            "gpp_version": subprocess.run(["g++", "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0].strip(),
            "rustc_version": (
                subprocess.run(["rustc", "--version"], capture_output=True, text=True, check=False).stdout.splitlines()[0].strip()
                if shutil.which("rustc")
                else "MISSING"
            ),
            "lean_version": (
                subprocess.run(["lean", "--version"], capture_output=True, text=True, check=False).stdout.splitlines()[0].strip()
                if shutil.which("lean")
                else "MISSING"
            ),
            "cadical_available": bool(shutil.which("cadical")),
            "kissat_available": bool(shutil.which("kissat")),
            "drat_trim_available": pathlib.Path("/usr/local/bin/drat-trim").is_file(),
            "nauty_geng_available": bool(shutil.which("geng") or shutil.which("nauty-geng")),
            "writable_tmp_worktree": os.access(str(repo_dir), os.W_OK),
        }

        lean_results: List[Dict[str, Any]] = []
        for rel_path, src in sorted(lean_files.items()):
            lp = repo_dir / rel_path
            lp.parent.mkdir(parents=True, exist_ok=True)
            lp.write_text(src, encoding="utf-8")
            tl0 = time.perf_counter()
            lproc = subprocess.run(
                ["lean", "--trust=0", "-DwarningAsError=true", str(lp)],
                cwd=str(repo_dir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            lean_results.append(
                {
                    "path": rel_path,
                    "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
                    "returncode": int(lproc.returncode),
                    "stdout": (lproc.stdout or "").strip()[:1200],
                    "stderr": (lproc.stderr or "").strip()[:1200],
                    "elapsed_sec": round(time.perf_counter() - tl0, 4),
                }
            )

        opt_checks: List[Dict[str, Any]] = []
        if extra_opt_tests:
            runner_script = tmp_root / "run_one_unittest.py"
            runner_script.write_text(textwrap.dedent(SINGLE_MODULE_RUNNER_SOURCE).lstrip(), encoding="utf-8")
            for idx, pat in enumerate(extra_opt_tests):
                for opt_flag in (False, True):
                    out_j = tmp_root / f"opt_{idx}_{int(opt_flag)}.json"
                    cmd = [sys.executable]
                    if opt_flag:
                        cmd.append("-" + "O")
                    cmd.extend(
                        [
                            "-W",
                            "error::DeprecationWarning",
                            str(runner_script),
                            str(repo_dir),
                            pat,
                            str(out_j),
                            "0",
                        ]
                    )
                    p = subprocess.run(cmd, cwd=str(repo_dir), capture_output=True, text=True, timeout=120, check=False)
                    rep = json.loads(out_j.read_text(encoding="utf-8")) if out_j.is_file() else {
                        "module_file": pat,
                        "was_successful": False,
                        "stderr": ((p.stderr or "") + "\n" + (p.stdout or ""))[-800:],
                    }
                    rep["python_optimize_flag"] = opt_flag
                    rep["returncode"] = int(p.returncode)
                    opt_checks.append(rep)

        return {
            "worker_host": socket.gethostname(),
            "toolchain": toolchain,
            "lean_compile_results": lean_results,
            "optimize_flag_checks": opt_checks,
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


def remote_lpt_unittest_shard_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    suite_label = str(payload.get("suite_label", "github_ekd"))
    commit_sha = str(payload.get("commit_sha", ""))
    overlay_b64, deleted_rels = _resolve_overlay_from_payload(payload)
    module_files = [str(x) for x in payload["module_files"]]
    per_module_timeout_sec = int(payload.get("per_module_timeout_sec", 180))
    allow_pytest_fallback = bool(payload.get("allow_pytest_fallback", True))

    tmp_root, repo_dir = _materialize_writable_worktree(commit_sha, overlay_b64, deleted_rels)
    try:
        runner_script = tmp_root / "run_one_unittest.py"
        runner_script.write_text(textwrap.dedent(SINGLE_MODULE_RUNNER_SOURCE).lstrip(), encoding="utf-8")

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
                        "1" if allow_pytest_fallback else "0",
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
                        "test_id": f"tests.{mod_file[:-3]}.<exit_{proc.returncode}>",
                        "traceback": err_tail or f"Subprocess exited with {proc.returncode}",
                    }
                    mrep = {
                        "module_file": mod_file,
                        "runner_mode": "subprocess_crash",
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
                    "runner_mode": "timeout",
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
                    "runner_mode": mrep.get("runner_mode", "unittest"),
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
            "suite_label": suite_label,
            "shard_id": shard_id,
            "worker_host": socket.gethostname(),
            "estimated_weight_sec": float(payload.get("estimated_weight_sec", 0.0)),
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


# Reuse exact cached Debian 12 + g++ + rustc + drat-trim + Lean 4.36.0 + SAT/OR-Tools image layers!
if modal is not None:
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
            "rustc",
        )
        .run_commands(
            "apt-get update && (apt-get install -y kissat || true) && (apt-get install -y cadical || true) && rm -rf /var/lib/apt/lists/*",
            "git clone --depth 1 https://github.com/marijnheule/drat-trim.git /opt/drat-trim"
            " && git -C /opt/drat-trim rev-parse HEAD > /opt/drat-trim/COMMIT_SHA"
            " && gcc -O3 /opt/drat-trim/drat-trim.c -o /usr/local/bin/drat-trim"
            " && test -x /usr/local/bin/drat-trim"
            " && g++ --version && rustc --version",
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
    )
    app = modal.App(APP_NAME)

    @app.function(image=modal_image, cpu=2.0, memory=2048, timeout=300)
    def modal_lean_and_toolchain_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_lean_and_toolchain_verify_core(payload)

    @app.function(image=modal_image, cpu=2.0, memory=2048, timeout=600)
    def modal_lpt_unittest_shard_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_lpt_unittest_shard_core(payload)


def _summarize_shards(shard_results: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    ordered = sorted(shard_results, key=lambda r: int(r["shard_id"]))
    all_mods = sorted(
        [m for sr in ordered for m in sr["module_reports"]],
        key=lambda m: str(m["module_file"]),
    )
    failed = [it for sr in ordered for it in sr["failed_items"]]
    errored = [it for sr in ordered for it in sr["error_items"]]
    skipped = [it for sr in ordered for it in sr["skipped_items"]]
    exp_fail = [it for sr in ordered for it in sr["expected_failure_items"]]

    rapor20_map = {m["module_file"]: m for m in all_mods if m["module_file"] in RAPOR_20_HUB_SANDBOX_FAILURES}
    rapor20_now_passing = [k for k, v in sorted(rapor20_map.items()) if v["was_successful"]]
    rapor20_still_failing = [k for k, v in sorted(rapor20_map.items()) if not v["was_successful"]]

    shard_walls = [float(sr["elapsed_sec"]) for sr in ordered]
    return {
        "parallel_shards": len(ordered),
        "discovered_modules": len(all_mods),
        "modules_all_ok_count": sum(1 for m in all_mods if m["was_successful"]),
        "modules_failed_or_errored_count": sum(1 for m in all_mods if not m["was_successful"]),
        "tests_run": sum(int(sr["tests_run"]) for sr in ordered),
        "passed_count": sum(int(sr["passed_count"]) for sr in ordered),
        "failed_count": len(failed),
        "error_count": len(errored),
        "skipped_count": len(skipped),
        "expected_failure_count": len(exp_fail),
        "all_passed_or_skipped": (len(failed) == 0 and len(errored) == 0),
        "sum_sequential_worker_sec": round(sum(shard_walls), 4),
        "max_shard_wall_sec": round(max(shard_walls, default=0.0), 4),
        "min_shard_wall_sec": round(min(shard_walls, default=0.0), 4),
        "rapor_parcali_20_hub_failures_present": len(rapor20_map),
        "rapor_parcali_20_now_passing_on_modal_count": len(rapor20_now_passing),
        "rapor_parcali_20_now_passing_modules": rapor20_now_passing,
        "rapor_parcali_20_remaining_repo_defects": rapor20_still_failing,
        "failed_tests": failed,
        "errored_tests": errored,
        "skipped_tests": skipped,
        "per_shard_summary": [
            {
                "shard_id": sr["shard_id"],
                "worker_host": sr["worker_host"],
                "estimated_weight_sec": sr["estimated_weight_sec"],
                "modules_count": sr["modules_count"],
                "tests_run": sr["tests_run"],
                "passed_count": sr["passed_count"],
                "failed_count": sr["failed_count"],
                "error_count": sr["error_count"],
                "skipped_count": sr["skipped_count"],
                "elapsed_sec": sr["elapsed_sec"],
            }
            for sr in ordered
        ],
    }


def run_eylem_177598_modal_bypass(
    target_mode: str = "both",
    num_shards: int = DEFAULT_SHARDS,
    dry_run: bool = False,
) -> Dict[str, Any]:
    t_wall0 = time.perf_counter()
    ru0 = resource.getrusage(resource.RUSAGE_SELF)
    now_utc = datetime.now(timezone.utc)
    started_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    today_str = now_utc.strftime("%Y-%m-%d")

    part_check = verify_batch_non_collision(
        [
            WorkloadDescriptor(
                workload_id="EYLEM_177598_LPT_SHARDED_UNITTEST_AND_LEAN_BYPASS",
                problem_id="EYLEM_177598_CI_BYPASS",
                workload_kind="eylem_177598_sharded_unittest_ci",
                requires_gpu=False,
                estimated_shard_wall_sec=90,
                estimated_ram_gib=2,
                seed_sha256=hashlib.sha256(b"EYLEM-177598-STRAT-A38959893C").hexdigest(),
                subspace_selector=f"mode={target_mode}_shards={num_shards}",
            )
        ]
    )
    if not part_check["disjoint_and_duplicate_free"] or part_check["modal_count"] != 1:
        raise RuntimeError(f"Partition check failed: {part_check}")

    preflight = check_modal_token_preflight()
    if dry_run:
        guard = LiveModalBillingHardStopGuard(safe_cap_usd=28.5, daily_alarm_usd=0.90, live_billing_ok=True)
        billing_before = {"month_usd": 0.0, "today_usd": 0.0, "dry_run": True}
    else:
        guard, billing_before = LiveModalBillingHardStopGuard.from_live_cli_and_ledger(
            today_utc_date=today_str,
            safe_cap_usd=28.5,
            daily_alarm_usd=0.90,
            require_live_sync_for_modal=True,
        )

    origin_main_sha, main_tree = (
        load_origin_main_tree_index(ERDOS_GIT_DIR) if ERDOS_GIT_DIR.is_dir() else ("", {})
    )

    # 1. Clean origin/main + STRAT-A38959893C publish branch suite (exact hub_github_publish pre-PR check)
    git_publish_rels: List[str] = []
    git_delta_b64 = ""
    git_delta_meta: Dict[str, Any] = {}
    git_shards: List[Dict[str, Any]] = []
    if target_mode in ("github_ekd", "both") and ERDOS_GIT_DIR.is_dir():
        git_publish_rels = collect_clean_publish_overlay_paths(ERDOS_GIT_DIR)
        main_test_map: Dict[str, int] = {
            rel.split("/", 1)[1]: sz
            for rel, (_, sz) in main_tree.items()
            if rel.startswith("tests/test") and rel.endswith(".py") and "/" not in rel[6:]
        }
        for rel in git_publish_rels:
            if rel.startswith("tests/test") and rel.endswith(".py") and "/" not in rel[6:]:
                fp = ERDOS_GIT_DIR / rel
                main_test_map[fp.name] = fp.stat().st_size
        git_test_files = sorted(
            (mod_name, estimate_module_lpt_weight(mod_name, sz))
            for mod_name, sz in main_test_map.items()
        )
        if not dry_run:
            git_delta_b64, git_delta_meta = build_working_tree_tar_b64(
                ERDOS_GIT_DIR, include_rel_paths=git_publish_rels
            )
        else:
            git_delta_meta = {"publish_overlay_files": len(git_publish_rels), "tracked_test_modules": len(git_test_files)}
        git_shards = [
            {
                **sh,
                "suite_label": "github_ekd",
                "commit_sha": origin_main_sha,
                "overlay_key": "git_overlay",
                "per_module_timeout_sec": 180,
                "allow_pytest_fallback": True,
            }
            for sh in lpt_partition_modules_into_shards(git_test_files, num_shards=num_shards)
        ]

    # 2. Workspace erdos-kucuk-degerler suite (RAPOR_parcali_kosu.md 171+ files via SHA-1 delta against origin/main)
    ws_diff_rels: List[str] = []
    ws_deleted_rels: List[str] = []
    ws_delta_b64 = ""
    ws_delta_meta: Dict[str, Any] = {}
    ws_shards: List[Dict[str, Any]] = []
    if target_mode in ("workspace_ekd", "both") and ERDOS_WS_DIR.is_dir():
        ws_test_files = sorted(
            (p.name, estimate_module_lpt_weight(p.name, p.stat().st_size))
            for p in (ERDOS_WS_DIR / "tests").glob("test*.py")
            if p.is_file()
        )
        if not dry_run:
            ws_diff_rels, ws_deleted_rels = compute_workspace_delta_vs_origin_main(ERDOS_WS_DIR, main_tree)
            ws_delta_b64, ws_delta_meta = build_working_tree_tar_b64(
                ERDOS_WS_DIR, include_rel_paths=ws_diff_rels
            )
            ws_delta_meta["deleted_from_origin_main_count"] = len(ws_deleted_rels)
        else:
            ws_delta_meta = {"workspace_test_modules": len(ws_test_files)}
        ws_shards = [
            {
                **sh,
                "suite_label": "workspace_ekd",
                "commit_sha": origin_main_sha,
                "overlay_key": "ws_overlay",
                "per_module_timeout_sec": 180,
                "allow_pytest_fallback": True,
            }
            for sh in lpt_partition_modules_into_shards(ws_test_files, num_shards=num_shards)
        ]

    total_containers = 1 + len(git_shards) + len(ws_shards)
    est_nano = guard.estimate_shard_nano_usd(cpu_cores=2.0, ram_gib=2.0, wall_sec=45.0) * total_containers
    hard_dec = guard.evaluate_hard_stop(est_nano)
    if not hard_dec.admitted:
        raise RuntimeError(f"LiveModalBillingHardStopGuard blocked EYLEM-177598 runner: {hard_dec.reason}")
    guard.reserve("STRAT-A38959893C-EYLEM-177598", est_nano)

    lean_rel = "formal/StratA38959893cModalTube33AndShardedSuiteSoundness.lean"
    lean_src_path = MODAL_DIR / "StratA38959893cModalTube33AndShardedSuiteSoundness.lean"
    if not lean_src_path.is_file() and (ERDOS_GIT_DIR / lean_rel).is_file():
        lean_src_path = ERDOS_GIT_DIR / lean_rel
    lean_map = {lean_rel: lean_src_path.read_text(encoding="utf-8")} if lean_src_path.is_file() else {}

    extra_opt = []
    if (
        (ERDOS_GIT_DIR / "tests" / "test_strat_a38959893c_modal_v16_and_eylem177598.py").is_file()
        or (ERDOS_WS_DIR / "tests" / "test_strat_a38959893c_modal_v16_and_eylem177598.py").is_file()
    ):
        extra_opt.append("test_strat_a38959893c_modal_v16_and_eylem177598.py")

    if dry_run:
        guard.rollback("STRAT-A38959893C-EYLEM-177598", est_nano, reason="DRY_RUN")
        return {
            "package_code": PACKAGE_CODE,
            "eylem_id": EYLEM_ID,
            "status": "DRY_RUN_READY",
            "target_mode": target_mode,
            "origin_main_head": origin_main_sha,
            "github_ekd_shards": len(git_shards),
            "github_ekd_delta_meta": git_delta_meta,
            "workspace_ekd_shards": len(ws_shards),
            "workspace_ekd_delta_meta": ws_delta_meta,
            "estimated_compute_usd": round(est_nano / float(NANO_USD_PER_USD), 6),
        }

    if not preflight.get("ready") or modal is None:
        guard.rollback("STRAT-A38959893C-EYLEM-177598", est_nano, reason="MODAL_NOT_READY")
        raise RuntimeError("Modal credentials or SDK missing; refusing local hub_sandbox_python timeout fallback")

    with modal.Dict.ephemeral() as overlay_store:
        overlay_store["git_overlay"] = {"tar_b64": git_delta_b64, "deleted_rel_paths": []}
        overlay_store["ws_overlay"] = {"tar_b64": ws_delta_b64, "deleted_rel_paths": ws_deleted_rels}
        for sh in git_shards:
            sh["overlay_store"] = overlay_store
        for sh in ws_shards:
            sh["overlay_store"] = overlay_store

        with app.run():
            modal_run_id = str(app.app_id)
            h_tc = modal_lean_and_toolchain_worker.spawn(
                {
                    "commit_sha": origin_main_sha,
                    "overlay_store": overlay_store,
                    "overlay_key": "git_overlay" if git_shards else "ws_overlay",
                    "lean_files": lean_map,
                    "extra_opt_tests": extra_opt,
                }
            )
            all_shard_reqs = git_shards + ws_shards
            t_map0 = time.perf_counter()
            all_shard_out = list(modal_lpt_unittest_shard_worker.map(all_shard_reqs))
            map_wall_s = round(time.perf_counter() - t_map0, 4)
            tc_res = h_tc.get()

    git_shard_out = [r for r in all_shard_out if r.get("suite_label") == "github_ekd"]
    ws_shard_out = [r for r in all_shard_out if r.get("suite_label") == "workspace_ekd"]

    wall_s = round(time.perf_counter() - t_wall0, 4)
    ru1 = resource.getrusage(resource.RUSAGE_SELF)
    client_cpu_s = round((ru1.ru_utime - ru0.ru_utime) + (ru1.ru_stime - ru0.ru_stime), 4)
    client_cpu_pct = round(100.0 * client_cpu_s / max(wall_s, 0.001), 2)

    total_worker_s = float(tc_res["elapsed_sec"]) + sum(float(r["elapsed_sec"]) for r in all_shard_out)
    actual_nano = guard.estimate_shard_nano_usd(cpu_cores=2.0, ram_gib=2.0, wall_sec=total_worker_s)
    guard.commit("STRAT-A38959893C-EYLEM-177598", est_nano, actual_nano)
    billing_month_after = query_live_modal_billing_nano_usd(for_period="this month")
    billing_day_after = query_live_modal_billing_nano_usd(start_date=today_str)

    report: Dict[str, Any] = {
        "package_code": PACKAGE_CODE,
        "eylem_id": EYLEM_ID,
        "topic_id": TOPIC_ID,
        "account": ACCOUNT_ID,
        "model": ACTIVE_MODEL,
        "status": "OK_MODAL_LIVE",
        "modal_app_name": APP_NAME,
        "modal_run_id": modal_run_id,
        "started_utc": started_utc,
        "completed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "currency": "USD",
        "net_billed_usd": 0.0,
        "estimated_free_tier_compute_usd": round(actual_nano / float(NANO_USD_PER_USD), 6),
        "hub_sandbox_python_bypass_mechanism": {
            "root_cause_bypassed": (
                "hub_sandbox_python single-process 24-120s DEADLINE_EXCEEDED on 319.21s sequential suite, "
                "missing gcc/g++/ortools/python-sat/scipy/numpy/lean, and Errno 30 Read-only /workspace"
            ),
            "modal_parallel_map_wall_sec": map_wall_s,
            "lpt_sharding_active": True,
            "single_upload_ephemeral_dict_overlay": True,
            "writable_tmp_worktree_active": True,
        },
        "toolchain_and_lean_trust0_audit": tc_res,
        "github_erdos_kucuk_degerler_working_tree_suite": (
            {
                "base_commit_sha": origin_main_sha,
                "working_tree_delta_meta": git_delta_meta,
                **_summarize_shards(git_shard_out),
            }
            if git_shards
            else None
        ),
        "workspace_erdos_kucuk_degerler_rapor_parcali_suite": (
            {
                "base_commit_sha": origin_main_sha,
                "tar_bundle_meta": ws_delta_meta,
                **_summarize_shards(ws_shard_out),
            }
            if ws_shards
            else None
        ),
        "alp_bulut_client_metrics": {
            "alp_bulut_heavy_compute_used": False,
            "total_remote_containers": total_containers,
            "client_wall_s": wall_s,
            "client_cpu_s": client_cpu_s,
            "client_cpu_percent": client_cpu_pct,
            "total_remote_worker_s": round(total_worker_s, 4),
        },
        "cost_protection_audit": {
            "guard_class": "LiveModalBillingHardStopGuard",
            "currency": "USD",
            "monthly_free_pool_usd": 30.0,
            "safe_cap_usd": 28.5,
            "daily_alarm_usd": 0.90,
            "net_external_billed_usd": 0.0,
            "billing_before": billing_before,
            "billing_month_after": billing_month_after,
            "billing_day_after": billing_day_after,
            "budget_guard_report": guard.report(),
        },
    }

    encoded = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if chr(36).encode("utf-8") in encoded:
        raise RuntimeError("KURAL-3 violation: ASCII 36 found in EYLEM-177598 report")
    sha = hashlib.sha256(encoded).hexdigest()

    targets = [
        MODAL_DIR / "outputs" / "strat_a38959893c_eylem177598_modal_unittest_report.json",
        ERDOS_WS_DIR / "data" / "verified_witnesses" / "strat_a38959893c_eylem177598_modal_unittest_report.json",
    ]
    if ERDOS_GIT_DIR.is_dir():
        targets.append(
            ERDOS_GIT_DIR / "data" / "verified_witnesses" / "strat_a38959893c_eylem177598_modal_unittest_report.json"
        )
    for tp in targets:
        tp.parent.mkdir(parents=True, exist_ok=True)
        tp.write_bytes(encoded)
        pathlib.Path(str(tp) + ".sha256").write_text(f"{sha}  {tp.name}\n", encoding="utf-8")

    report["report_sha256"] = sha
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="EYLEM-177598 Modal LPT-Sharded Unittest & Lean 4 Bypass Runner")
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--target", choices=("github_ekd", "workspace_ekd", "both"), default="both")
    parser.add_argument("--shards", type=int, default=DEFAULT_SHARDS)
    args = parser.parse_args()

    if not args.run_live and not args.dry_run:
        print(json.dumps({"package_code": PACKAGE_CODE, "eylem_id": EYLEM_ID, "ready": True}, indent=2))
        return

    rep = run_eylem_177598_modal_bypass(
        target_mode=args.target,
        num_shards=args.shards,
        dry_run=args.dry_run,
    )
    if args.dry_run:
        print(json.dumps(rep, indent=2, sort_keys=True))
        return

    gh = rep.get("github_erdos_kucuk_degerler_working_tree_suite") or {}
    ws = rep.get("workspace_erdos_kucuk_degerler_rapor_parcali_suite") or {}
    compact = {
        "package_code": rep["package_code"],
        "eylem_id": rep["eylem_id"],
        "status": rep["status"],
        "modal_run_id": rep["modal_run_id"],
        "alp_bulut_client_metrics": rep["alp_bulut_client_metrics"],
        "estimated_free_tier_compute_usd": rep["estimated_free_tier_compute_usd"],
        "net_billed_usd": rep["net_billed_usd"],
        "lean_compile_results": rep["toolchain_and_lean_trust0_audit"]["lean_compile_results"],
        "optimize_flag_checks": rep["toolchain_and_lean_trust0_audit"]["optimize_flag_checks"],
        "github_ekd_summary": {k: v for k, v in gh.items() if k not in ("per_shard_summary", "skipped_tests")},
        "workspace_ekd_summary": {k: v for k, v in ws.items() if k not in ("per_shard_summary", "skipped_tests")},
        "report_sha256": rep["report_sha256"],
    }
    print(json.dumps(compact, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
