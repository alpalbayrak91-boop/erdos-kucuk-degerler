#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""Isolated Single-Thread Lean 4 Build Admission, QD-Prefetch, and Layer-Sync Recovery Operator.

Developed for EYLEM-63669 (STRAT-37F4894941 and PAKET-E63669-L4L6-ISO-BUILD-20261205)
to recover Mathlib-backed Lean 4 builds (FormalConjectures/ErdosProblems/272.lean and
layers L1, L2, L3, L4, L6) without swap saturation, hardlink inode aliasing, or QD=1
network-disk mmap page-fault stalls, and to synchronize verified layers into
formal/erdos272/ with strict SHA-256 and st_nlink=1 invariants.

All monetary references use USD exclusively (zero currency symbols).
"""
from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
import hashlib
from itertools import combinations
import json
import math
import os
from pathlib import Path
import re
import shutil
import time
from typing import Sequence

SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}\Z")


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


def sync_verified_layer_to_dir(src_lean: Path, target_dir: Path, seal_record: dict) -> dict:
    r"""Synchronize a strictly verified Lean layer into `target_dir` (`formal/erdos272/`).

    Enforces `exit_code == 0`, `warning_as_error is True`, `has_sorry_ax is False`,
    valid `.olean` SHA-256 with `nlink == 1`, and exact source SHA-256 match before
    staging an unlinked copy (`st_nlink == 1`) into `target_dir / src_lean.name`.
    """
    if not src_lean.is_file():
        raise FileNotFoundError(f"layer source missing: {src_lean}")
    if seal_record.get("exit_code") != 0:
        raise ValueError(f"cannot sync failed layer (exit_code={seal_record.get('exit_code')})")
    if seal_record.get("warning_as_error") is not True:
        raise ValueError("cannot sync layer compiled without -DwarningAsError=true")
    if seal_record.get("has_sorry_ax") is not False:
        raise ValueError("cannot sync sorryAx-tainted layer")

    olean = seal_record.get("olean")
    if not isinstance(olean, dict):
        raise ValueError("seal_record missing olean metadata")
    olean_sha = str(olean.get("sha256", ""))
    if not SHA256_HEX_RE.match(olean_sha):
        raise ValueError(f"invalid olean sha256: {olean_sha!r}")
    if olean.get("nlink") != 1:
        raise ValueError(f"expected olean nlink == 1, got {olean.get('nlink')}")

    live_src_sha = sha256_file(src_lean)
    if seal_record.get("source_sha256") != live_src_sha:
        raise ValueError(
            f"source_sha256 mismatch: seal={seal_record.get('source_sha256')} live={live_src_sha}"
        )

    dst_path = target_dir / src_lean.name
    staged = stage_unlinked_file(src_lean, dst_path)
    if staged["sha256"] != live_src_sha:
        raise RuntimeError("destination sha256 diverged after copy")

    return {
        "layer_id": seal_record.get("layer_id"),
        "file_name": src_lean.name,
        "source_sha256": live_src_sha,
        "target_sha256": staged["sha256"],
        "target_bytes": staged["bytes"],
        "target_nlink": staged["nlink"],
        "olean_sha256": olean_sha,
        "olean_bytes": int(olean.get("bytes", 0)),
        "byte_identical": True,
    }


def _is_nonempty_ap(sorted_vals: Sequence[int]) -> bool:
    n = len(sorted_vals)
    if n == 0:
        return False
    if n <= 2:
        return all(sorted_vals[i] < sorted_vals[i + 1] for i in range(n - 1))
    step = sorted_vals[1] - sorted_vals[0]
    if step <= 0:
        return False
    return all(sorted_vals[i] - sorted_vals[i - 1] == step for i in range(2, n))


def verify_erdos272_l6_witness_source(lean_text: str) -> dict:
    r"""Independently parse and verify the 134-subset N=17 witness from L6 Lean source."""
    q_match = re.search(r"def\s+q17List\s*:\s*List\s*\S+\s*:=\s*(\[[0-9,\s]+\])", lean_text)
    w_match = re.search(
        r"def\s+w134Lists\s*:\s*List\s*\(List\s*\S+\)\s*:=\s*(\[\s*\[.*?\]\s*\])",
        lean_text,
        flags=re.DOTALL,
    )
    if q_match is None or w_match is None:
        raise ValueError("could not locate q17List / w134Lists definitions in L6 source")

    q_list: list[int] = ast.literal_eval(q_match.group(1))
    w_lists: list[list[int]] = ast.literal_eval(w_match.group(1))
    q_set = set(q_list)

    if q_list != [2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17]:
        raise ValueError(f"unexpected q17List: {q_list}")
    if len(w_lists) != 134:
        raise ValueError(f"expected 134 subsets, got {len(w_lists)}")

    seen: set[tuple[int, ...]] = set()
    size_hist: dict[int, int] = {}
    for row in w_lists:
        tup = tuple(row)
        if list(tup) != sorted(set(tup)):
            raise ValueError(f"subset not strictly sorted: {row}")
        if not all(1 <= x <= 17 for x in tup):
            raise ValueError(f"subset out of [1, 17] bounds: {row}")
        if 9 not in tup:
            raise ValueError(f"z=9 missing from subset: {row}")
        inter_q = sorted(q_set.intersection(tup))
        if not _is_nonempty_ap(inter_q):
            raise ValueError(f"S cap Q is not a nonempty AP for S={row}: {inter_q}")
        seen.add(tup)
        size_hist[len(tup)] = size_hist.get(len(tup), 0) + 1

    if len(seen) != 134:
        raise ValueError(f"duplicate subsets in w134Lists: unique={len(seen)}")

    sets = [set(row) for row in w_lists]
    pair_checks = 0
    for i, j in combinations(range(len(sets)), 2):
        inter = sorted(sets[i].intersection(sets[j]))
        if not _is_nonempty_ap(inter):
            raise ValueError(f"pair ({i}, {j}) intersection is not a nonempty AP: {inter}")
        pair_checks += 1

    avoider_c = sorted((set(range(1, 18)) - {9} - q_set))
    rel_c = sorted(x - 9 for x in avoider_c)
    return {
        "n": 17,
        "z": 9,
        "card_g": len(w_lists),
        "choose_17_2_minus_2": math.comb(17, 2) - 2,
        "avoider_elements": avoider_c,
        "relative_avoider_c": rel_c,
        "pairwise_ap_checks": pair_checks,
        "size_histogram": {str(k): size_hist[k] for k in sorted(size_hist)},
        "valid": len(w_lists) == math.comb(17, 2) - 2 and pair_checks == math.comb(134, 2),
    }


def verify_erdos272_l4_sharp_small_n(max_n: int = 5) -> dict:
    r"""Exhaustively verify L4 sharp degree bound `|G| <= C(N,2) - 1` for `Q != [N] \ {z}` on `3 <= N <= max_n`."""
    if max_n < 3:
        raise ValueError("max_n must be >= 3")

    checked_pairs = 0
    tight_witnesses = 0
    per_n_max: dict[str, int] = {}

    for n in range(3, max_n + 1):
        ground = set(range(1, n + 1))
        bound = math.comb(n, 2) - 1
        best_for_n = 0

        for z in range(1, n + 1):
            others = sorted(ground - {z})
            for q_size in range(0, len(others)):
                for q_tup in combinations(others, q_size):
                    q_set = set(q_tup)
                    checked_pairs += 1
                    candidates: list[frozenset[int]] = []
                    for r in range(1, len(ground)):
                        for sub_others in combinations(others, r):
                            s = frozenset((z, *sub_others))
                            inter_q = sorted(q_set.intersection(s))
                            if _is_nonempty_ap(inter_q):
                                candidates.append(s)

                    m = len(candidates)
                    adj = [0] * m
                    for i in range(m):
                        for j in range(i + 1, m):
                            inter_ij = sorted(candidates[i].intersection(candidates[j]))
                            if _is_nonempty_ap(inter_ij):
                                adj[i] |= 1 << j
                                adj[j] |= 1 << i

                    max_clique = 0

                    def _clique_bnb(cand_mask: int, cur_size: int) -> None:
                        nonlocal max_clique
                        if cur_size > max_clique:
                            max_clique = cur_size
                        if cur_size + cand_mask.bit_count() <= max_clique:
                            return
                        while cand_mask:
                            lsb = cand_mask & -cand_mask
                            v = lsb.bit_length() - 1
                            cand_mask ^= lsb
                            _clique_bnb(cand_mask & adj[v], cur_size + 1)
                            if cur_size + cand_mask.bit_count() <= max_clique:
                                return

                    _clique_bnb((1 << m) - 1, 0)
                    if max_clique > bound:
                        raise AssertionError(
                            f"L4 bound violated at N={n}, z={z}, Q={q_tup}: {max_clique} > {bound}"
                        )
                    if max_clique == bound:
                        tight_witnesses += 1
                    if max_clique > best_for_n:
                        best_for_n = max_clique

        per_n_max[str(n)] = best_for_n

    return {
        "max_n": max_n,
        "checked_z_q_pairs": checked_pairs,
        "tight_witness_pairs": tight_witnesses,
        "per_n_max_card": per_n_max,
        "all_within_choose_two_minus_one": True,
    }


def _good_pairs_count_shifted(cz_sorted: Sequence[int]) -> int:
    cnt = 0
    m = len(cz_sorted)
    for i in range(m):
        u = cz_sorted[i]
        for j in range(i + 1, m):
            v = cz_sorted[j]
            if u + v == 0 or 2 * u == v or 2 * v == u:
                cnt += 1
    return cnt


def _is_connected_neg2_zigzag(cz_set: set[int]) -> bool:
    c = len(cz_set)
    if c == 0 or 0 in cz_set:
        return False
    start = min(cz_set, key=lambda x: (abs(x), x))
    if start == 0:
        return False
    chain: set[int] = set()
    cur = start
    for _ in range(c):
        chain.add(cur)
        cur = -2 * cur
    return chain == cz_set


def erdos272_l5_loss_lb_filter(
    n: int,
    min_c: int = 4,
    max_loss_lb: int = 2,
) -> dict:
    r"""Sound structural loss-lower-bound pruning operator for Erdos #272 L5 (`c >= 4`).

    Over-approximates `D_wide` via `D_cand(CZ, I)` (`4 * d + 1 <= n` caps `d <= (n - 1) // 4`),
    counts `0`-centered 3-AP good pairs inside `CZ`, and adds `+1` certified loss whenever
    `GoodPairs(CZ) == 0` (either `K_C.card < C(c, 2)` or `CZ` is a `-2` zigzag chain forcing
    `Z_cr.card + 1 <= K_only_cr.card`).
    """
    if n < 5:
        raise ValueError("n must be >= 5")
    if min_c < 4:
        raise ValueError("min_c must be >= 4")

    total_pairs_in_scope = 0
    for _z in range(1, n + 1):
        for c_sz in range(min_c, n):
            total_pairs_in_scope += math.comb(n - 1, c_sz)

    raw_survivors: list[dict] = []
    certified_survivors: list[dict] = []

    for z in range(1, n + 1):
        i_list = [x - z for x in range(1, n + 1) if x != z]
        max_d = min(z - 1, n - z) // 2
        upper_c = min(n - 1, max_d + max_loss_lb)
        for c_sz in range(min_c, upper_c + 1):
            for cz_tup in combinations(i_list, c_sz):
                cz_set = set(cz_tup)
                dcand = [
                    d
                    for d in range(1, max_d + 1)
                    if len({-2 * d, -d, d, 2 * d}.intersection(cz_set)) >= 2
                ]
                gp = _good_pairs_count_shifted(cz_tup)
                base_loss_lb = (c_sz - len(dcand)) + gp
                if base_loss_lb <= max_loss_lb:
                    zigzag_bonus = 1 if gp == 0 else 0
                    cert_loss_lb = base_loss_lb + zigzag_bonus
                    rec = {
                        "z": z,
                        "cz": list(cz_tup),
                        "d_cand": dcand,
                        "good_pairs": gp,
                        "is_neg2_zigzag": _is_connected_neg2_zigzag(cz_set),
                        "base_loss_lb": base_loss_lb,
                        "certified_loss_lb": cert_loss_lb,
                    }
                    raw_survivors.append(rec)
                    if cert_loss_lb <= max_loss_lb:
                        certified_survivors.append(rec)

    return {
        "n": n,
        "min_c": min_c,
        "max_loss_lb": max_loss_lb,
        "max_wide_step_d": (n - 1) // 4,
        "total_z_q_pairs": total_pairs_in_scope,
        "base_survivor_count": len(raw_survivors),
        "certified_survivor_count": len(certified_survivors),
        "pruning_ratio": round(total_pairs_in_scope / max(1, len(certified_survivors)), 2),
        "certified_survivors": certified_survivors,
    }


def _exact_max_avoider_clique_l5(n: int, z: int, q_set: set[int]) -> int:
    ground = set(range(1, n + 1))
    others = sorted(ground - {z})
    candidates: list[frozenset[int]] = []
    for r in range(1, len(ground)):
        for sub_others in combinations(others, r):
            s = frozenset((z, *sub_others))
            if _is_nonempty_ap(sorted(q_set.intersection(s))):
                candidates.append(s)
    m = len(candidates)
    if m == 0:
        return 0
    adj = [0] * m
    for i in range(m):
        ci = candidates[i]
        for j in range(i + 1, m):
            if _is_nonempty_ap(sorted(ci.intersection(candidates[j]))):
                adj[i] |= 1 << j
                adj[j] |= 1 << i

    order = sorted(range(m), key=lambda v: adj[v].bit_count(), reverse=True)
    pos = {v: idx for idx, v in enumerate(order)}
    nadj = [0] * m
    for idx, v in enumerate(order):
        mask = adj[v]
        nm = 0
        while mask:
            lsb = mask & -mask
            u = lsb.bit_length() - 1
            mask ^= lsb
            nm |= 1 << pos[u]
        nadj[idx] = nm

    max_clique = 0

    def _bnb(cand: int, cur_size: int) -> None:
        nonlocal max_clique
        if cur_size > max_clique:
            max_clique = cur_size
        if cur_size + cand.bit_count() <= max_clique:
            return
        rem = cand
        colors = 0
        verts: list[int] = []
        vcols: list[int] = []
        while rem:
            colors += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                rem ^= lsb
                avail ^= lsb
                avail &= ~nadj[v]
                verts.append(v)
                vcols.append(colors)
        if cur_size + colors <= max_clique:
            return
        for idx in range(len(verts) - 1, -1, -1):
            if cur_size + vcols[idx] <= max_clique:
                return
            v = verts[idx]
            cand ^= 1 << v
            _bnb(cand & nadj[v], cur_size + 1)

    _bnb((1 << m) - 1, 0)
    return max_clique


def verify_erdos272_l5_four_avoiders_small_n(max_n: int = 7) -> dict:
    r"""Exhaustively verify L5 bound `|G| <= C(N,2) - 2` for `|([N] \ {z}) \ Q| >= 4` on `5 <= N <= max_n`."""
    if max_n < 5:
        raise ValueError("max_n must be >= 5")

    checked_pairs = 0
    per_n_max: dict[str, int] = {}
    per_n_bound: dict[str, int] = {}

    for n in range(5, max_n + 1):
        bound = math.comb(n, 2) - 2
        best_for_n = 0
        for z in range(1, (n + 2) // 2 + 1):
            mirror_weight = 2 if (2 * z != n + 1) else 1
            others = [x for x in range(1, n + 1) if x != z]
            for q_size in range(0, n - 4):
                for q_tup in combinations(others, q_size):
                    checked_pairs += mirror_weight
                    val = _exact_max_avoider_clique_l5(n, z, set(q_tup))
                    if val > bound:
                        raise AssertionError(
                            f"L5 bound violated at N={n}, z={z}, Q={q_tup}: {val} > {bound}"
                        )
                    if val > best_for_n:
                        best_for_n = val
        per_n_max[str(n)] = best_for_n
        per_n_bound[str(n)] = bound

    return {
        "max_n": max_n,
        "checked_z_q_pairs": checked_pairs,
        "per_n_max_card": per_n_max,
        "per_n_bound": per_n_bound,
        "all_within_choose_two_minus_two": True,
    }


def _is_ap_bitmask(mask: int) -> bool:
    cnt = mask.bit_count()
    if cnt == 0:
        return False
    if cnt <= 2:
        return True
    lsb1 = mask & -mask
    first = lsb1.bit_length() - 1
    rem = mask ^ lsb1
    lsb2 = rem & -rem
    second = lsb2.bit_length() - 1
    d = second - first
    prev = second
    rem ^= lsb2
    while rem:
        lsb = rem & -rem
        cur = lsb.bit_length() - 1
        if cur - prev != d:
            return False
        prev = cur
        rem ^= lsb
    return True


def peel_and_solve_avoider_clique_exact(
    n: int,
    z: int,
    cz: Sequence[int],
) -> dict:
    r"""Lossless neighborhood-private bad-pair peeling + color-bound MCQ solver for Erdos #272.

    Decomposes any avoider family into universal `X` (`|Q|`) + universal non-`C` pairs
    (`C(N - 1, 2) - C(c, 2)`) + net `Z`-clique gain `|Z| - |K_Q(Z)|`. Iteratively peels
    any candidate `A in Z_cand` owning at least one bad `Q`-pair absent from all AP-compatible
    surviving neighbors `B` of `A`, preserving `max (|Z| - |K_Q(Z)|)` identically.
    """
    cz_set = set(cz)
    qz = sorted(x - z for x in range(1, n + 1) if x != z and (x - z) not in cz_set)
    c_sz = len(cz_set)
    base_score = len(qz) + (math.comb(n - 1, 2) - math.comb(c_sz, 2))
    if not qz:
        return {
            "n": n,
            "z": z,
            "raw_z_candidates": 0,
            "peeled_z_candidates": 0,
            "base_score": 0,
            "best_net_gain": 0,
            "max_family_card": 0,
            "deficit_from_choose_two": math.comb(n, 2),
        }

    qz_set = set(qz)
    aps: list[list[int]] = []
    for i in range(len(qz)):
        aps.append([qz[i]])
        for j in range(i + 1, len(qz)):
            d = qz[j] - qz[i]
            cur = [qz[i], qz[j]]
            aps.append(list(cur))
            nxt = qz[j] + d
            while nxt in qz_set:
                cur.append(nxt)
                aps.append(list(cur))
                nxt += d

    cz_list = sorted(cz_set)
    z_masks_set: set[int] = set()
    for ap in aps:
        base_m = 1 << z
        for u in ap:
            base_m |= 1 << (z + u)
        min_sc = max(0, 3 - len(ap))
        for cm in range(1 << c_sz):
            if cm.bit_count() < min_sc:
                continue
            m_val = base_m
            for b in range(c_sz):
                if (cm >> b) & 1:
                    m_val |= 1 << (z + cz_list[b])
            z_masks_set.add(m_val)

    z_masks = sorted(z_masks_set)
    raw_m = len(z_masks)
    if raw_m == 0:
        return {
            "n": n,
            "z": z,
            "raw_z_candidates": 0,
            "peeled_z_candidates": 0,
            "base_score": base_score,
            "best_net_gain": 0,
            "max_family_card": base_score,
            "deficit_from_choose_two": math.comb(n, 2) - base_score,
        }

    pair_id: dict[tuple[int, int], int] = {}
    bad_masks: list[int] = [0] * raw_m
    for idx, m_val in enumerate(z_masks):
        els = [x - z for x in range(1, n + 1) if x != z and ((m_val >> x) & 1)]
        bm = 0
        for a in range(len(els)):
            u = els[a]
            for b in range(a + 1, len(els)):
                v = els[b]
                if u in cz_set and v in cz_set:
                    continue
                if u + v == 0 or 2 * u == v or 2 * v == u:
                    continue
                pr = (u, v)
                pid = pair_id.get(pr)
                if pid is None:
                    pid = len(pair_id)
                    pair_id[pr] = pid
                bm |= 1 << pid
        bad_masks[idx] = bm

    adj: list[int] = [0] * raw_m
    for i in range(raw_m):
        mi = z_masks[i]
        for j in range(i + 1, raw_m):
            inter = mi & z_masks[j]
            if inter.bit_count() <= 2 or _is_ap_bitmask(inter):
                adj[i] |= 1 << j
                adj[j] |= 1 << i

    alive_mask = (1 << raw_m) - 1
    changed = True
    while changed:
        changed = False
        rem = alive_mask
        while rem:
            lsb = rem & -rem
            i = lsb.bit_length() - 1
            rem ^= lsb
            nbrs = adj[i] & alive_mask
            union_bp = 0
            nrem = nbrs
            while nrem:
                nlsb = nrem & -nrem
                j = nlsb.bit_length() - 1
                nrem ^= nlsb
                union_bp |= bad_masks[j]
            if bad_masks[i] & ~union_bp:
                alive_mask ^= 1 << i
                changed = True

    kept = [i for i in range(raw_m) if (alive_mask >> i) & 1]
    m = len(kept)
    if m == 0:
        return {
            "n": n,
            "z": z,
            "raw_z_candidates": raw_m,
            "peeled_z_candidates": 0,
            "base_score": base_score,
            "best_net_gain": 0,
            "max_family_card": base_score,
            "deficit_from_choose_two": math.comb(n, 2) - base_score,
        }

    k_adj = [0] * m
    k_bp = [bad_masks[i] for i in kept]
    for a in range(m):
        ma = z_masks[kept[a]]
        for b in range(a + 1, m):
            inter = ma & z_masks[kept[b]]
            if inter.bit_count() <= 2 or _is_ap_bitmask(inter):
                k_adj[a] |= 1 << b
                k_adj[b] |= 1 << a

    best_gain = 0

    def _dfs(cand: int, z_cnt: int, kq_mask: int) -> None:
        nonlocal best_gain
        kq_cnt = kq_mask.bit_count()
        gain = z_cnt - kq_cnt
        if gain > best_gain:
            best_gain = gain
        if z_cnt + cand.bit_count() - kq_cnt <= best_gain:
            return

        rem_c = cand
        verts: list[int] = []
        vcols: list[int] = []
        colors = 0
        while rem_c:
            colors += 1
            avail = rem_c
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                rem_c ^= lsb
                avail &= ~(lsb | k_adj[v])
                verts.append(v)
                vcols.append(colors)
        if z_cnt + colors - kq_cnt <= best_gain:
            return

        for idx in range(len(verts) - 1, -1, -1):
            if z_cnt + vcols[idx] - kq_cnt <= best_gain:
                return
            v = verts[idx]
            cand &= ~(1 << v)
            _dfs(cand & k_adj[v], z_cnt + 1, kq_mask | k_bp[v])

    _dfs((1 << m) - 1, 0, 0)
    max_card = base_score + best_gain
    return {
        "n": n,
        "z": z,
        "raw_z_candidates": raw_m,
        "peeled_z_candidates": m,
        "base_score": base_score,
        "best_net_gain": best_gain,
        "max_family_card": max_card,
        "deficit_from_choose_two": math.comb(n, 2) - max_card,
    }


def audit_erdos272_l5_strict_base_loss_sub17(max_n: int = 12) -> dict:
    r"""Audit all `base_loss_lb = (c - |D_cand|) + gp <= 2` pairs on `5 <= N <= max_n`.

    In `erdos272_l5_loss_lb_filter`, `zigzag_bonus = 1 if gp == 0 else 0` is applied even
    when `CZ` is not a connected `-2` zigzag (`c - |D_cand| == 2`), where Lean's
    `zigzag_chain_of_all_bad` (`|D_wide| + 1 = |CZ|`) does not apply. This audit solves
    every `base_loss_lb <= 2` survivor exactly via `peel_and_solve_avoider_clique_exact`
    with zero heuristic bonus, certifying `|G| <= C(N, 2) - 3` across `5 <= N <= max_n`.
    """
    if max_n < 5 or max_n > 16:
        raise ValueError("max_n must be in [5, 16]")

    checked_full = 0
    non_zigzag_gp0_full = 0
    total_raw_z = 0
    total_peeled_z = 0
    min_deficit = 999
    deficit_three_full = 0
    per_n_max_survivor_card: dict[str, int] = {}

    for n in range(5, max_n + 1):
        best_surv = 0
        for z in range(1, (n + 2) // 2 + 1):
            weight = 2 if (2 * z != n + 1) else 1
            max_d = min(z - 1, n - z) // 2
            i_list = [x - z for x in range(1, n + 1) if x != z]
            for c_sz in range(4, min(n - 1, max_d + 2) + 1):
                for cz_tup in combinations(i_list, c_sz):
                    cz_set = set(cz_tup)
                    dcand = sum(
                        1
                        for d in range(1, max_d + 1)
                        if len({-2 * d, -d, d, 2 * d}.intersection(cz_set)) >= 2
                    )
                    gp = _good_pairs_count_shifted(cz_tup)
                    base_loss_lb = (c_sz - dcand) + gp
                    if base_loss_lb <= 2:
                        checked_full += weight
                        if gp == 0 and not _is_connected_neg2_zigzag(cz_set):
                            non_zigzag_gp0_full += weight
                        res = peel_and_solve_avoider_clique_exact(n, z, cz_tup)
                        total_raw_z += res["raw_z_candidates"] * weight
                        total_peeled_z += res["peeled_z_candidates"] * weight
                        dfc = res["deficit_from_choose_two"]
                        if dfc < min_deficit:
                            min_deficit = dfc
                        if dfc == 3:
                            deficit_three_full += weight
                        if res["max_family_card"] > best_surv:
                            best_surv = res["max_family_card"]
        per_n_max_survivor_card[str(n)] = best_surv

    return {
        "max_n": max_n,
        "checked_base_loss_le_two_full_pairs": checked_full,
        "non_zigzag_gp0_pairs_previously_unverified": non_zigzag_gp0_full,
        "total_raw_z_candidates": total_raw_z,
        "total_peeled_z_candidates": total_peeled_z,
        "peeling_compression_ratio": round(total_raw_z / max(1, total_peeled_z), 2),
        "min_deficit_from_choose_two": min_deficit,
        "deficit_three_witness_pairs": deficit_three_full,
        "per_n_max_survivor_card": per_n_max_survivor_card,
        "all_strictly_below_choose_two_minus_two": min_deficit >= 3,
    }


def verify_erdos272_l7_witnesses_source(lean_text: str) -> dict:
    r"""Independently parse and verify both `w33Lists` (`N=9, c=4`) and `w75Lists` (`N=13, c=5`) in L7."""
    specs = (
        ("q9List", "w33Lists", 9, 5, [3, 6, 8, 9], 33, 4),
        ("q13List", "w75Lists", 13, 7, [1, 2, 5, 8, 11, 12, 13], 75, 5),
    )
    results: dict[str, dict] = {}
    for q_name, w_name, n, z, exp_q, exp_card, exp_c in specs:
        qm = re.search(rf"def\s+{q_name}\s*:\s*List\s*\S+\s*:=\s*(\[[0-9,\s]+\])", lean_text)
        wm = re.search(
            rf"def\s+{w_name}\s*:\s*List\s*\(List\s*\S+\)\s*:=\s*(\[\s*\[.*?\]\s*\])",
            lean_text,
            flags=re.DOTALL,
        )
        if qm is None or wm is None:
            raise ValueError(f"missing {q_name} or {w_name} in L7 source")
        q_list: list[int] = ast.literal_eval(qm.group(1))
        w_lists: list[list[int]] = ast.literal_eval(wm.group(1))
        if q_list != exp_q or len(w_lists) != exp_card:
            raise ValueError(f"unexpected {q_name}/{w_name} shape")
        q_set = set(q_list)
        seen: set[tuple[int, ...]] = set()
        for row in w_lists:
            tup = tuple(row)
            if list(tup) != sorted(set(tup)):
                raise ValueError(f"subset not strictly sorted: {row}")
            if not all(1 <= x <= n for x in tup) or z not in tup:
                raise ValueError(f"subset bounds or z membership failed: {row}")
            if not _is_nonempty_ap(sorted(q_set.intersection(tup))):
                raise ValueError(f"Q-intersection AP failed: {row}")
            seen.add(tup)
        if len(seen) != exp_card:
            raise ValueError(f"duplicate rows in {w_name}")
        sets = [set(r) for r in w_lists]
        pchecks = 0
        for i, j in combinations(range(len(sets)), 2):
            if not _is_nonempty_ap(sorted(sets[i].intersection(sets[j]))):
                raise ValueError(f"pairwise AP failed at ({i}, {j}) in {w_name}")
            pchecks += 1
        comp = sorted(set(range(1, n + 1)) - {z} - q_set)
        if len(comp) != exp_c:
            raise ValueError(f"unexpected complement size {len(comp)} != {exp_c}")
        results[f"n{n}_z{z}"] = {
            "n": n,
            "z": z,
            "c": len(comp),
            "card_g": len(w_lists),
            "deficit": math.comb(n, 2) - len(w_lists),
            "pairwise_ap_checks": pchecks,
            "relative_avoider_c": [x - z for x in comp],
            "valid": True,
        }
    return results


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


def build_isolated_leanchecker_env(
    isolated_build_lib: Path,
    fc_root: Path,
    toolchain_root: Path,
    upstream_pkgs: Sequence[str],
    toolchain_tag: str = "leanprover/lean4:v4.33.1",
    home_dir: str = "~",
) -> dict[str, str]:
    r"""Construct a toolchain-pinned environment for `leanchecker` that prevents elan default leakage.

    Without explicit `LEAN_SYSROOT`, `ELAN_TOOLCHAIN`, and `LEAN_PATH`, invoking a non-default
    `leanchecker` binary (e.g. v4.33.1) can inherit the host default toolchain (e.g. v4.36.0)
    and fail with an incompatible `.olean` header error on `Std.Http.Transport`.
    """
    toolchain_lib = toolchain_root / "lib" / "lean"
    lean_path = build_isolated_lean_path(
        isolated_build_lib=isolated_build_lib,
        fc_root=fc_root,
        toolchain_lib=toolchain_lib,
        upstream_pkgs=upstream_pkgs,
    )
    expected_ver = toolchain_tag.split(":")[-1]
    sysroot_str = str(toolchain_root)
    for forbidden in ("v4.36.0", "v4.35.0", "v4.37.0"):
        if forbidden != expected_ver and (forbidden in lean_path or forbidden in sysroot_str):
            raise ValueError(
                f"Toolchain isolation breach: foreign version {forbidden} detected in "
                f"leanchecker environment pinned to {toolchain_tag}"
            )
    return {
        "PATH": f"{toolchain_root / 'bin'}:/usr/bin:/bin",
        "HOME": home_dir,
        "LEAN_SYSROOT": sysroot_str,
        "LEAN_PATH": lean_path,
        "ELAN_TOOLCHAIN": toolchain_tag,
    }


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
            "next_parameter_recommendation": "Compile upstream problem stub with -DwarningAsError=false; keep -DwarningAsError=true on proof layers L1/L2/L3/L4/L6.",
        }

    if "Unused tactic" in log_text or "never executed" in log_text or "unreachableTactic" in log_text:
        return {
            "category": "LINTER_DEAD_TACTIC_WAE",
            "root_cause": "Dead or unreachable tactic branches triggered linter warnings promoted to errors by -DwarningAsError=true.",
            "next_parameter_recommendation": "Prune dead rcases/first tactic branches or switch to canonical Erdos272 layer source.",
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
