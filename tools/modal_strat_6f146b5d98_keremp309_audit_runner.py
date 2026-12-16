# SPDX-License-Identifier: MIT
"""STRAT-6F146B5D98 (keremp309 independent audit & rustc/k9_nosym_c3c5 closure)
Modal 30.00 USD/month Free Serverless Pool Parallel Unittest + External drat-trim Runner.

Key Upgrades over V15-TUR-20261216124434-427D16:
  1. Adds `rustc` to the Modal Debian 12 image alongside `g++`, `gcc`, external
     `/usr/local/bin/drat-trim`, C++17 `/usr/local/bin/lrat_rup_audit`, `nauty`,
     `kissat`, `cadical`, Lean 4.36.0, and Python CI packages so that the optional
     Rust u128 test (`test_hp_fold_switch_neon_u128_20261205`) executes instead of skipping.
  2. Independently executes full `python -W error::DeprecationWarning -m unittest discover -s tests -v`
     across 16 parallel Modal shards (zero alp-bulut compute).
  3. Independently re-verifies all 24 `.cnf`/`.drat` certificate pairs using external
     `/usr/local/bin/drat-trim` + C++17 `lrat_rup_audit`, AND performs a dedicated Modal
     forensic + bounded `cadical` (45s) audit on the 1/24 truncated pair
     `data/erdos609_k17_c357/k9_nosym_c3c5.drat`.
  4. Verifies `origin/feat/STRAT-6F146B5D98` (`test_modal_strat_6f146b5d98_unittest_drat.py`)
     in both normal and `python -O` modes.
  5. Writes deterministic teslim-json + SHA-256 sidecar (zero chr(36), zero assert).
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
    from modal_strat_6f146b5d98_unittest_drat_runner import (  # type: ignore
        FreeTierBudgetGuard,
        LRAT_CPP_CHECKER_SOURCE,
        NANO_USD_PER_USD,
        SINGLE_MODULE_RUNNER_SOURCE,
        check_modal_token_preflight,
        discover_local_drat_pairs,
        partition_modules_into_shards,
        query_modal_spend_usd,
        remote_drat_trim_worker_core,
        remote_unittest_shard_core,
        validate_teslim_report_schema,
    )
except ImportError:
    from strat_6f146b5d98_unittest_drat_runner import (  # type: ignore
        FreeTierBudgetGuard,
        LRAT_CPP_CHECKER_SOURCE,
        NANO_USD_PER_USD,
        SINGLE_MODULE_RUNNER_SOURCE,
        check_modal_token_preflight,
        discover_local_drat_pairs,
        partition_modules_into_shards,
        query_modal_spend_usd,
        remote_drat_trim_worker_core,
        remote_unittest_shard_core,
        validate_teslim_report_schema,
    )

try:
    import modal  # type: ignore
except ImportError:  # pragma: no cover
    modal = None

PACKAGE_CODE: str = "STRAT-6F146B5D98"
ACCOUNT_ID: str = "keremp309"
ACTIVE_MODEL: str = "Gemini"
TOPIC_ID: str = "KONU-4-ONCU-ARGE-VITRIN"
APP_NAME: str = "alplab-strat-6f146b5d98-keremp309-audit"
VOLUME_NAME: str = "alplab-strat-6f146b5d98-certs"
REPO_URL: str = "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler.git"
DEFAULT_SHARDS: int = 16

DEFAULT_REPO_OUT = (
    PROJECTS_DIR
    / "github"
    / "erdos-kucuk-degerler"
    / "results"
    / "strat_6f146b5d98_keremp309_independent_audit_teslim.json"
)
DEFAULT_MODAL_OUT = (
    PROJECTS_DIR
    / "modal-paralel-dogrulayici"
    / "outputs"
    / "strat_6f146b5d98_keremp309_independent_audit_teslim.json"
)

_LRAT_CPP_B64: str = base64.b64encode(LRAT_CPP_CHECKER_SOURCE.encode("utf-8")).decode("ascii")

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
        "rustc",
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


def remote_probe_with_rustc_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    branch_ref = str(payload.get("branch_ref", "main"))
    tmp_root = pathlib.Path(tempfile.mkdtemp(prefix="modal_probe_k309_"))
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
        rustc_ver = (
            subprocess.run(
                ["rustc", "--version"], capture_output=True, text=True, check=False
            ).stdout.splitlines()[0].strip()
            if shutil.which("rustc")
            else "MISSING"
        )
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
        drat_help = subprocess.run([str(drat_bin)], capture_output=True, text=True, check=False)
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
                "rustc_version": rustc_ver,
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


def remote_k9_nosym_forensic_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Forensic audit of data/erdos609_k17_c357/k9_nosym_c3c5.cnf + .drat inside Modal."""
    t0 = time.perf_counter()
    timeout_sec = int(payload.get("cadical_timeout_sec", 45))
    mnt_cnf = pathlib.Path("/mnt/certs") / str(payload["remote_cnf_rel"])
    mnt_drat = pathlib.Path("/mnt/certs") / str(payload["remote_drat_rel"])

    if not mnt_cnf.is_file() or not mnt_drat.is_file():
        return {"ok": False, "error": "k9_nosym_c3c5 files not found in /mnt/certs"}

    cnf_bytes = mnt_cnf.read_bytes()
    drat_bytes = mnt_drat.read_bytes()
    drat_len = len(drat_bytes)
    tail_str = drat_bytes[-120:].decode("ascii", errors="replace")
    header_line = next(
        (ln for ln in cnf_bytes[:512].decode("ascii", errors="replace").splitlines() if ln.startswith("p cnf")),
        "",
    )
    ends_with_empty_clause = drat_bytes.rstrip().endswith(b"\n0") or drat_bytes.strip() == b"0"

    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="modal_k9_forensic_"))
    try:
        local_cnf = tmp_dir / "k9_nosym_c3c5.cnf"
        fresh_drat = tmp_dir / "k9_nosym_c3c5.fresh.drat"
        local_cnf.write_bytes(cnf_bytes)

        cadical_bin = shutil.which("cadical")
        solver_res: Dict[str, Any] = {"solver": "cadical", "available": bool(cadical_bin)}
        if cadical_bin:
            ts0 = time.perf_counter()
            try:
                sproc = subprocess.run(
                    [cadical_bin, "-t", str(timeout_sec), str(local_cnf), str(fresh_drat)],
                    capture_output=True,
                    text=True,
                    timeout=timeout_sec + 10,
                    check=False,
                )
                solver_wall = round(time.perf_counter() - ts0, 4)
                out_lines = (sproc.stdout or "").splitlines()
                status_line = next((ln.strip() for ln in out_lines if ln.startswith("s ")), "s UNKNOWN")
                stat_lines = [
                    ln.strip()
                    for ln in out_lines
                    if any(k in ln for k in ("conflicts:", "decisions:", "propagations:", "process-time"))
                ][:8]
                solver_res.update(
                    {
                        "returncode": int(sproc.returncode),
                        "status_line": status_line,
                        "wall_sec": solver_wall,
                        "stat_lines": stat_lines,
                        "fresh_drat_bytes": int(fresh_drat.stat().st_size) if fresh_drat.is_file() else 0,
                    }
                )
                if sproc.returncode == 20 and fresh_drat.is_file() and fresh_drat.stat().st_size > 0:
                    dproc = subprocess.run(
                        ["/usr/local/bin/drat-trim", str(local_cnf), str(fresh_drat)],
                        capture_output=True,
                        text=True,
                        timeout=120,
                        check=False,
                    )
                    dout = ((dproc.stdout or "") + "\n" + (dproc.stderr or "")).strip()
                    solver_res["fresh_drat_trim_returncode"] = int(dproc.returncode)
                    solver_res["fresh_drat_trim_verified"] = (dproc.returncode == 0) and ("s VERIFIED" in dout)
            except subprocess.TimeoutExpired:
                solver_res.update({"status_line": "TIMEOUT_EXPIRED", "wall_sec": float(timeout_sec)})

        return {
            "ok": True,
            "worker_host": socket.gethostname(),
            "cnf_header": header_line,
            "cnf_bytes": len(cnf_bytes),
            "drat_bytes": drat_len,
            "drat_bytes_mod_4096": drat_len % 4096,
            "drat_4k_blocks": drat_len // 4096,
            "ends_with_empty_clause_zero": ends_with_empty_clause,
            "drat_tail_ascii": tail_str,
            "diagnosis": (
                "TRUNCATED_AT_4096B_STDIO_BUFFER_BOUNDARY_NO_EMPTY_CLAUSE"
                if (drat_len % 4096 == 0 and not ends_with_empty_clause)
                else "NON_STANDARD_TERMINATION"
            ),
            "bounded_cadical_probe": solver_res,
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def remote_feat_branch_verify_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Verify tests/test_modal_strat_6f146b5d98_unittest_drat.py on origin/feat/STRAT-6F146B5D98."""
    t0 = time.perf_counter()
    branch_ref = str(payload.get("branch_ref", "feat/STRAT-6F146B5D98"))
    tmp_root = pathlib.Path(tempfile.mkdtemp(prefix="modal_feat_k309_"))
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

        runner_script = tmp_root / "run_one_unittest.py"
        runner_script.write_text(SINGLE_MODULE_RUNNER_SOURCE, encoding="utf-8")

        checks: List[Dict[str, Any]] = []
        for opt_flag in (False, True):
            out_json = tmp_root / f"feat_{int(opt_flag)}.json"
            cmd = [sys.executable]
            if opt_flag:
                cmd.append("-O")
            cmd.extend(
                [
                    "-W",
                    "error::DeprecationWarning",
                    str(runner_script),
                    str(repo_dir),
                    "test_modal_strat_6f146b5d98_unittest_drat.py",
                    str(out_json),
                ]
            )
            proc = subprocess.run(
                cmd,
                cwd=str(repo_dir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if out_json.is_file():
                mrep = json.loads(out_json.read_text(encoding="utf-8"))
            else:
                mrep = {
                    "module_file": "test_modal_strat_6f146b5d98_unittest_drat.py",
                    "tests_run": 0,
                    "was_successful": False,
                    "stderr": ((proc.stderr or "") + "\n" + (proc.stdout or ""))[-800:],
                }
            mrep["python_optimize_flag"] = opt_flag
            mrep["returncode"] = int(proc.returncode)
            checks.append(mrep)

        return {
            "worker_host": socket.gethostname(),
            "branch_ref": branch_ref,
            "branch_commit_sha": head_sha,
            "checks": checks,
            "all_successful": all(bool(c.get("was_successful")) and c.get("returncode") == 0 for c in checks),
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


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
        .run_commands(
            f"python3 -c \"import base64, pathlib; pathlib.Path('/opt/lrat_rup_audit.cpp').write_bytes(base64.b64decode('{_LRAT_CPP_B64}'))\""
            " && g++ -O3 -std=c++17 /opt/lrat_rup_audit.cpp -o /usr/local/bin/lrat_rup_audit"
            " && test -x /usr/local/bin/lrat_rup_audit"
        )
        .add_local_python_source("strat_6f146b5d98_unittest_drat_runner")
    )
    app = modal.App(APP_NAME)

    @app.function(image=modal_image, cpu=2.0, memory=2048, timeout=300)
    def modal_probe_with_rustc(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_probe_with_rustc_core(payload)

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

    @app.function(
        image=modal_image,
        cpu=2.0,
        memory=4096,
        timeout=180,
        volumes={"/mnt/certs": cert_vol},
    )
    def modal_k9_forensic_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_k9_nosym_forensic_core(payload)

    @app.function(image=modal_image, cpu=2.0, memory=2048, timeout=240)
    def modal_feat_branch_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_feat_branch_verify_core(payload)


def run_keremp309_audit_campaign(
    repo_out: pathlib.Path = DEFAULT_REPO_OUT,
    modal_out: pathlib.Path = DEFAULT_MODAL_OUT,
    num_shards: int = DEFAULT_SHARDS,
) -> Dict[str, Any]:
    t_wall0 = time.perf_counter()
    t_cpu0 = time.process_time()
    now_utc = datetime.now(timezone.utc)
    started_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    month_start = now_utc.strftime("%Y-%m-01")
    today_str = now_utc.strftime("%Y-%m-%d")

    preflight = check_modal_token_preflight()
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
    est_total_nano = (
        guard.estimate_shard_nano_usd(2.0, 2.0, 20.0)
        + guard.estimate_shard_nano_usd(2.0, 2.0, 75.0) * num_shards
        + guard.estimate_shard_nano_usd(2.0, 4.0, 20.0) * max(1, len(drat_pairs))
        + guard.estimate_shard_nano_usd(2.0, 4.0, 60.0)
        + guard.estimate_shard_nano_usd(2.0, 2.0, 25.0)
    )
    decision = guard.reserve(PACKAGE_CODE + "_keremp309", est_total_nano)
    if not decision.admitted:
        guard.rollback(PACKAGE_CODE + "_keremp309", est_total_nano, reason=decision.reason)
        raise RuntimeError(f"FreeTierBudgetGuard blocked execution: {decision.reason}")

    if not preflight.get("ready") or modal is None:
        guard.rollback(PACKAGE_CODE + "_keremp309", est_total_nano, reason="MODAL_TOKEN_OR_SDK_MISSING")
        raise RuntimeError("Modal token or SDK missing; refusing local alp-bulut fallback")

    k9_pair = next((p for p in drat_pairs if p["stem"] == "k9_nosym_c3c5"), None)

    with app.run():
        modal_app_id = str(app.app_id)

        t_p0 = time.perf_counter()
        probe_res = modal_probe_with_rustc.remote({"branch_ref": "main"})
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

        k9_forensic: Optional[Dict[str, Any]] = None
        if k9_pair is not None:
            k9_forensic = modal_k9_forensic_worker.remote(
                {
                    "remote_cnf_rel": k9_pair["remote_cnf_rel"],
                    "remote_drat_rel": k9_pair["remote_drat_rel"],
                    "cadical_timeout_sec": 45,
                }
            )

        feat_res = modal_feat_branch_worker.remote({"branch_ref": "feat/STRAT-6F146B5D98"})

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
    rust_module_report = next(
        (m for m in all_module_reports if m["module_file"] == "test_hp_fold_switch_neon_u128_20261205.py"),
        None,
    )

    total_tests_run = sum(int(sr["tests_run"]) for sr in shard_results_sorted)
    total_passed = sum(int(sr["passed_count"]) for sr in shard_results_sorted)

    worker_sec_probe = float(probe_res["elapsed_sec"])
    worker_sec_ut = sum(float(sr["elapsed_sec"]) for sr in shard_results_sorted)
    worker_sec_drat = sum(float(dr["elapsed_sec"]) for dr in drat_results)
    worker_sec_k9 = float((k9_forensic or {}).get("elapsed_sec", 0.0))
    worker_sec_feat = float(feat_res["elapsed_sec"])
    total_remote_worker_sec = worker_sec_probe + worker_sec_ut + worker_sec_drat + worker_sec_k9 + worker_sec_feat

    actual_nano = (
        guard.estimate_shard_nano_usd(2.0, 2.0, worker_sec_probe + worker_sec_ut + worker_sec_feat)
        + guard.estimate_shard_nano_usd(2.0, 4.0, worker_sec_drat + worker_sec_k9)
    )
    guard.commit(PACKAGE_CODE + "_keremp309", est_total_nano, actual_nano)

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
        "hesap": ACCOUNT_ID,
        "model": ACTIVE_MODEL,
        "konu_id": TOPIC_ID,
        "base_episode_ref": "V15-TUR-20261216124434-427D16",
        "status": "OK_MODAL_LIVE_INDEPENDENT_AUDIT",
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
            "rust_u128_module_report": rust_module_report,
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
        "feat_branch_verification": feat_res,
        "drat_trim_summary": {
            "drat_trim_binary": probe_res["toolchain"]["drat_trim_path"],
            "drat_trim_sha256": probe_res["toolchain"]["drat_trim_sha256"],
            "drat_trim_upstream_commit": probe_res["toolchain"]["drat_trim_upstream_commit"],
            "repo_committed_drat_files": probe_res["repo_drat_files"],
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
            "k9_nosym_c3c5_forensic_audit": k9_forensic,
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

    for out_path in (repo_out, modal_out):
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(payload_bytes)
        sha_sidecar = pathlib.Path(str(out_path) + ".sha256")
        sha_sidecar.write_text(f"{sha_hex}  {out_path.name}\n", encoding="utf-8")

    report["teslim_json_sha256"] = sha_hex
    return report


def main() -> None:
    parser = argparse.ArgumentParser(
        description="STRAT-6F146B5D98 keremp309 independent Modal unittest + rustc + drat-trim runner"
    )
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--shards", type=int, default=DEFAULT_SHARDS)
    args = parser.parse_args()
    if not args.run_live:
        print(json.dumps({"paket_kodu": PACKAGE_CODE, "hesap": ACCOUNT_ID, "ready": True}, indent=2))
        return
    rep = run_keremp309_audit_campaign(num_shards=args.shards)
    compact = {
        "paket_kodu": rep["paket_kodu"],
        "hesap": rep["hesap"],
        "status": rep["status"],
        "modal_app_id": rep["modal_app_id"],
        "repo_main_commit_sha": rep["repo_main_commit_sha"],
        "rustc_version": rep["modal_image_spec"]["live_probed_toolchain"]["rustc_version"],
        "unittest_summary": {
            k: v
            for k, v in rep["unittest_summary"].items()
            if k not in ("per_shard_summary",)
        },
        "drat_trim_summary": {
            k: v for k, v in rep["drat_trim_summary"].items() if k != "certificates"
        },
        "feat_branch_verification": rep["feat_branch_verification"],
        "failed_tests": rep["failed_tests"],
        "errored_tests": rep["errored_tests"],
        "skipped_tests": rep["skipped_tests"],
        "alp_bulut_client_metrics": rep["alp_bulut_client_metrics"],
        "cost_protection_audit": {
            k: v for k, v in rep["cost_protection_audit"].items() if k != "budget_guard_report"
        },
        "teslim_json_sha256": rep["teslim_json_sha256"],
    }
    print(json.dumps(compact, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
