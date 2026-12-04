#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""Isolated Single-Thread Lean 4 Build Admission, QD-Prefetch, and Hardlink-Safe Recovery Operator.

Developed for EYLEM-63669 (STRAT-37F4894941) to recover Mathlib-backed Lean 4
builds (FormalConjectures/ErdosProblems/272.lean and layers L1, L2, L3) without
swap saturation, hardlink inode aliasing, or QD=1 network-disk mmap page-fault stalls.

All monetary references use USD exclusively (zero currency symbols).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import time
from typing import Sequence


@dataclass(frozen=True)
class AdmissionDecision:
    r"""Admission decision and concrete systemd/Lean parameters for an isolated run."""

    admitted: bool
    reason: str
    max_safe_workers: int
    recommended_threads: int
    recommended_memory_max_gib: int
    recommended_cpu_quota_pct: int
    recommended_io_class: str
    recommended_io_priority: int
    estimated_swap_spill_mib: float


def sha256_file(path: Path) -> str:
    r"""Compute hex SHA-256 digest of a file in 1 MiB chunks."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1048576), b""):
            digest.update(chunk)
    return digest.hexdigest()


def prefetch_olean_page_cache(olean_dirs: Sequence[Path], max_workers: int = 16) -> dict:
    r"""Warm OS page cache (`buff/cache`) across `.olean` trees at high I/O queue depth.

    Single-threaded `lean -j 1` faults in imported `.olean` modules sequentially at
    queue depth QD=1, stalling on network block storage (`pd-balanced`). Pre-reading
    `.olean` files with `max_workers` lightweight I/O threads warms reclaimable OS
    page cache with zero extra Lean heap allocation.
    """
    if max_workers <= 0:
        raise ValueError("max_workers must be positive")

    targets: list[Path] = []
    for d in olean_dirs:
        if not d.is_dir():
            continue
        for dirpath, _, filenames in os.walk(d, followlinks=False):
            for fname in filenames:
                if fname.endswith(".olean"):
                    targets.append(Path(dirpath) / fname)

    def _read_one(fpath: Path) -> tuple[int, int]:
        total_b = 0
        try:
            with fpath.open("rb") as handle:
                while True:
                    chunk = handle.read(1048576)
                    if not chunk:
                        break
                    total_b += len(chunk)
            return (1, total_b)
        except OSError:
            return (0, 0)

    t0 = time.monotonic()
    files_warmed = 0
    bytes_warmed = 0
    if targets:
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            for ok, nbytes in pool.map(_read_one, targets):
                files_warmed += ok
                bytes_warmed += nbytes
    elapsed = round(time.monotonic() - t0, 4)
    return {
        "candidate_files": len(targets),
        "files_warmed": files_warmed,
        "bytes_warmed": bytes_warmed,
        "mib_warmed": round(bytes_warmed / (1024.0 * 1024.0), 2),
        "max_workers": max_workers,
        "elapsed_sec": elapsed,
    }


def evaluate_admission_gate(
    avail_ram_mib: float,
    swap_used_mib: float,
    swap_total_mib: float,
    load_1m: float,
    cpu_cores: int,
    expected_peak_rss_mib: float,
    reserve_ram_mib: float = 4096.0,
    max_load_per_core: float = 2.0,
    active_hardlink_pids: Sequence[int] = (),
) -> AdmissionDecision:
    r"""Evaluate whether a single-threaded isolated Lean build can run without swap spill."""
    if cpu_cores <= 0:
        raise ValueError("cpu_cores must be positive")
    if expected_peak_rss_mib <= 0:
        raise ValueError("expected_peak_rss_mib must be positive")

    usable_ram = max(0.0, avail_ram_mib - reserve_ram_mib)
    max_safe_workers = int(usable_ram // expected_peak_rss_mib)
    spill_single = max(0.0, round(expected_peak_rss_mib - avail_ram_mib, 2))
    safe_mem_gib = max(4, int(math.ceil((expected_peak_rss_mib * 1.18) / 1024.0)))

    if active_hardlink_pids:
        return AdmissionDecision(
            admitted=False,
            reason=f"BLOCKED_ACTIVE_HARDLINK_PROC:{list(active_hardlink_pids)}",
            max_safe_workers=max_safe_workers,
            recommended_threads=1,
            recommended_memory_max_gib=safe_mem_gib,
            recommended_cpu_quota_pct=100,
            recommended_io_class="best-effort",
            recommended_io_priority=6,
            estimated_swap_spill_mib=spill_single,
        )

    if max_safe_workers < 1:
        return AdmissionDecision(
            admitted=False,
            reason="BLOCKED_INSUFFICIENT_AVAILABLE_RAM",
            max_safe_workers=0,
            recommended_threads=1,
            recommended_memory_max_gib=safe_mem_gib,
            recommended_cpu_quota_pct=100,
            recommended_io_class="best-effort",
            recommended_io_priority=6,
            estimated_swap_spill_mib=spill_single,
        )

    if load_1m > cpu_cores * max_load_per_core:
        return AdmissionDecision(
            admitted=False,
            reason=f"BLOCKED_HOST_LOAD_HIGH:{load_1m:.2f}>{cpu_cores * max_load_per_core:.2f}",
            max_safe_workers=max_safe_workers,
            recommended_threads=1,
            recommended_memory_max_gib=safe_mem_gib,
            recommended_cpu_quota_pct=100,
            recommended_io_class="best-effort",
            recommended_io_priority=6,
            estimated_swap_spill_mib=0.0,
        )

    _ = (swap_used_mib, swap_total_mib)
    return AdmissionDecision(
        admitted=True,
        reason="ADMITTED_SINGLE_WORKER_ZERO_SWAP_SPILL",
        max_safe_workers=max_safe_workers,
        recommended_threads=1,
        recommended_memory_max_gib=safe_mem_gib,
        recommended_cpu_quota_pct=100,
        recommended_io_class="best-effort",
        recommended_io_priority=6,
        estimated_swap_spill_mib=0.0,
    )


def stage_unlinked_file(src: Path, dst: Path) -> dict:
    r"""Copy `src` to `dst` after unlinking `dst`, guaranteeing `st_nlink == 1`."""
    if not src.is_file():
        raise FileNotFoundError(f"source file missing: {src}")
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists() or dst.is_symlink():
        dst.unlink()
    shutil.copyfile(src, dst)
    src_stat = src.stat()
    dst_stat = dst.stat()
    if dst_stat.st_nlink != 1:
        raise RuntimeError(f"expected st_nlink == 1 on isolated copy, got {dst_stat.st_nlink}")
    if src_stat.st_dev == dst_stat.st_dev and src_stat.st_ino == dst_stat.st_ino:
        raise RuntimeError("isolated copy shares inode with source file")
    return {
        "path": str(dst),
        "bytes": dst_stat.st_size,
        "nlink": dst_stat.st_nlink,
        "inode": dst_stat.st_ino,
        "sha256": sha256_file(dst),
    }


def scan_hardlink_chain(root_dir: Path, max_files: int = 50000) -> dict:
    r"""Bounded hardlink census (`st_nlink > 1`) across a directory tree."""
    total_files = 0
    hardlinked_files = 0
    max_nlink = 1
    histogram: dict[int, int] = {}
    samples: list[dict] = []

    if not root_dir.is_dir():
        return {
            "root": str(root_dir),
            "exists": False,
            "total_files": 0,
            "hardlinked_files": 0,
            "max_nlink": 0,
            "nlink_histogram": {},
            "samples": [],
        }

    for dirpath, _, filenames in os.walk(root_dir, followlinks=False):
        for fname in filenames:
            if total_files >= max_files:
                break
            fpath = Path(dirpath) / fname
            try:
                st = fpath.lstat()
            except OSError:
                continue
            if not os.path.isfile(fpath) or os.path.islink(fpath):
                continue
            total_files += 1
            if st.st_nlink > 1:
                hardlinked_files += 1
                if st.st_nlink > max_nlink:
                    max_nlink = st.st_nlink
                histogram[st.st_nlink] = histogram.get(st.st_nlink, 0) + 1
                if len(samples) < 10:
                    samples.append({
                        "path": str(fpath),
                        "inode": st.st_ino,
                        "nlink": st.st_nlink,
                        "bytes": st.st_size,
                    })
        if total_files >= max_files:
            break

    return {
        "root": str(root_dir),
        "exists": True,
        "total_files": total_files,
        "hardlinked_files": hardlinked_files,
        "max_nlink": max_nlink if hardlinked_files > 0 else 1,
        "nlink_histogram": {str(k): histogram[k] for k in sorted(histogram)},
        "samples": samples,
    }


def build_isolated_lean_path(
    isolated_build_lib: Path,
    fc_root: Path,
    toolchain_lib: Path,
    upstream_pkgs: Sequence[str],
) -> str:
    r"""Construct `LEAN_PATH` with isolated `build/lib/lean` prepended ahead of read-only caches."""
    entries = [str(isolated_build_lib)]
    for pkg in upstream_pkgs:
        entries.append(str(fc_root / ".lake" / "packages" / pkg / ".lake" / "build" / "lib" / "lean"))
    entries.append(str(fc_root / ".lake" / "build" / "lib" / "lean"))
    entries.append(str(toolchain_lib))
    return ":".join(entries)


def classify_lean_failure(
    exit_code: int,
    log_text: str,
    ru_maxrss_mib: float = 0.0,
    memory_max_mib: float = 0.0,
) -> dict:
    r"""Classify a Lean 4 layer compilation outcome into an actionable root-cause bucket."""
    if exit_code == 0:
        if "sorryAx" in log_text:
            return {
                "category": "SORRY_AX_TAINTED",
                "root_cause": "Kernel #print axioms output contains sorryAx placeholder axiom.",
                "next_parameter_recommendation": "Replace remaining sorry proof obligations before sealing.",
            }
        return {
            "category": "CLEAN_PASS",
            "root_cause": "none",
            "next_parameter_recommendation": "Keep single-thread -j 1 and isolated LEAN_PATH overlay.",
        }

    if exit_code in (137, -9) or (memory_max_mib > 0 and ru_maxrss_mib >= 0.98 * memory_max_mib):
        rec_gib = max(9, int(math.ceil((max(ru_maxrss_mib, memory_max_mib) * 1.25) / 1024.0)))
        return {
            "category": "CGROUP_MEMORY_OR_OOM",
            "root_cause": "Peak RSS hit cgroup MemoryMax cap or kernel OOM killer during Mathlib environment load.",
            "next_parameter_recommendation": (
                f"Set MemoryMax={rec_gib}G with -j 1 and omit --trust=0 on Mathlib imports unless "
                "9 GiB RAM headroom is reserved."
            ),
        }

    if "declaration uses `sorry`" in log_text or "declaration uses 'sorry'" in log_text:
        return {
            "category": "UPSTREAM_SORRY_STUB_WAE",
            "root_cause": "Upstream problem statement file contains sorry declarations promoted to error by -DwarningAsError=true.",
            "next_parameter_recommendation": "Compile upstream problem stub with -DwarningAsError=false; keep -DwarningAsError=true on proof layers L1/L2/L3.",
        }

    if "Unused tactic" in log_text or "never executed" in log_text or "unreachableTactic" in log_text:
        return {
            "category": "LINTER_DEAD_TACTIC_WAE",
            "root_cause": "Dead or unreachable tactic branches triggered linter warnings promoted to errors by -DwarningAsError=true.",
            "next_parameter_recommendation": "Prune dead rcases/first tactic branches or switch to canonical Erdos272DegreeTheorem.lean.",
        }

    if "must be contained in root directory" in log_text:
        return {
            "category": "ROOT_DIR_CONTAINMENT",
            "root_cause": "Input .lean path lies outside the package root passed to -R / --root when emitting -o .olean.",
            "next_parameter_recommendation": "Stage unlinked source copy inside isolated_ws and pass -R <isolated_ws> -o <olean_path>.",
        }

    if "failed to create file '=" in log_text:
        return {
            "category": "CLI_OUTPUT_PATH_SYNTAX",
            "root_cause": "Short flag -o=<path> passed literal '=' prefix in output filename instead of separate ['-o', path] arguments.",
            "next_parameter_recommendation": "Pass ['-o', path] and ['-i', ilean_path] as separate argv tokens (or '--o=' + path).",
        }

    if "does not exist" in log_text or "incompatible header" in log_text:
        return {
            "category": "VERSION_OR_IMPORT_MISMATCH",
            "root_cause": "Missing prerequisite .olean on LEAN_PATH or toolchain version mismatch against leanprover/lean4:v4.33.1.",
            "next_parameter_recommendation": "Compile L0 (272.olean) into isolated build/lib/lean first and pin leanprover/lean4:v4.33.1.",
        }

    return {
        "category": "OTHER_COMPILE_ERROR",
        "root_cause": "Lean elaboration or kernel typechecking error in layer source.",
        "next_parameter_recommendation": "Inspect layer log diagnostic lines under single-thread -j 1.",
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EYLEM-63669 isolated Lean build admission auditor")
    parser.add_argument("--avail-ram-mib", type=float, default=31240.0)
    parser.add_argument("--swap-used-mib", type=float, default=11040.0)
    parser.add_argument("--swap-total-mib", type=float, default=16384.0)
    parser.add_argument("--load-1m", type=float, default=13.90)
    parser.add_argument("--cpu-cores", type=int, default=12)
    parser.add_argument("--peak-rss-mib", type=float, default=7600.0)
    args = parser.parse_args(argv)

    decision = evaluate_admission_gate(
        avail_ram_mib=args.avail_ram_mib,
        swap_used_mib=args.swap_used_mib,
        swap_total_mib=args.swap_total_mib,
        load_1m=args.load_1m,
        cpu_cores=args.cpu_cores,
        expected_peak_rss_mib=args.peak_rss_mib,
    )
    print(json.dumps({"cost_usd": "0.0000 USD", "decision": asdict(decision)}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
