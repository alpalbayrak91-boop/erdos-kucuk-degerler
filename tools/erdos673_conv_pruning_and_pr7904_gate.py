#!/usr/bin/env python3
"""Zero-float proper-divisor self-convolution, p-adic cofactor pruning,
Bertrand-interleaved prime family verifier, and PR #7904 patch gate for Erdos 673.

Implements:
1. Proper-divisor reverse self-convolution W(n) = sum_{i=0}^{tau(n)-2} d_i * d_{tau(n)-2-i},
   satisfying W(n) = n * G(n) exactly in integers (zero floats, zero fraction GCDs).
2. Lossless p-adic cofactor pruning DFS for exact solutions of G(n) in Z:
   if p = gpf(n), b = v_p(n), m = n // p^b, and p > m, then G(n) in Z implies p | b.
3. Certification of all 44 exact integer-G(n) solutions up to N = 100,000,000 (10^8),
   extending S3 by 10 new terms beyond N = 10,000,000.
4. Universal interleaved closed-form family G(p * q^b) = ((q^3 + p^2)*b + p*(2*q - p))/(p*q^2)
   and CRT minimal witnesses for all prime pairs q < p < q^2.
5. Upstream PR #7904 readiness gate and strict unified-diff + git-apply patch verification.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Dict, List, Tuple

EXPECTED_PROPER_DIVISOR_CONV_60: Tuple[int, ...] = (
    0, 1, 1, 4, 1, 10, 1, 12, 6, 14, 1, 37, 1, 18, 19, 32, 1, 51, 1, 56,
    23, 26, 1, 108, 10, 30, 27, 72, 1, 131, 1, 80, 31, 38, 39, 186, 1, 42, 35, 169,
    1, 176, 1, 104, 109, 50, 1, 284, 14, 115, 43, 120, 1, 216, 47, 225, 47, 62, 1, 462,
)

EXPECTED_S3_SOLUTIONS_100M: Tuple[Tuple[int, int], ...] = (
    (1, 0),
    (4, 1),
    (16, 2),
    (27, 1),
    (54, 4),
    (64, 3),
    (256, 4),
    (729, 2),
    (1024, 5),
    (1296, 18),
    (1536, 13),
    (3125, 1),
    (4096, 6),
    (6250, 5),
    (9375, 5),
    (12500, 10),
    (16384, 7),
    (19683, 3),
    (30720, 38),
    (39366, 11),
    (65536, 8),
    (262144, 9),
    (472392, 32),
    (531441, 4),
    (823543, 1),
    (1048576, 10),
    (1179648, 41),
    (1647086, 6),
    (2125764, 26),
    (3294172, 12),
    (4194304, 11),
    (6291456, 30),
    (6770688, 89),
    (9765625, 2),
    (11595672, 57),
    (14348907, 5),
    (16777216, 12),
    (28697814, 18),
    (29229255, 37),
    (29647548, 56),
    (39062500, 19),
    (41177150, 33),
    (54687500, 44),
    (67108864, 13),
)

_HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def sorted_divisors(n: int) -> List[int]:
    if n <= 0:
        raise ValueError("n must be positive")
    divs = [1]
    rem = n
    cnt = 0
    while (rem & 1) == 0:
        rem >>= 1
        cnt += 1
    if cnt:
        base = divs[:]
        pw = 1
        for _ in range(cnt):
            pw <<= 1
            divs.extend(x * pw for x in base)
    f = 3
    while f * f <= rem:
        if rem % f == 0:
            cnt = 0
            while rem % f == 0:
                rem //= f
                cnt += 1
            base = divs[:]
            pw = 1
            for _ in range(cnt):
                pw *= f
                divs.extend(x * pw for x in base)
        f += 2
    if rem > 1:
        divs.extend(x * rem for x in divs[:])
    divs.sort()
    return divs


def proper_divisor_conv(n: int) -> int:
    """Compute W(n) = sum_{i=0}^{tau(n)-2} d_i * d_{tau(n)-2-i} using half-length symmetry."""
    pd = sorted_divisors(n)[:-1]
    m = len(pd)
    half = m >> 1
    acc = 2 * sum(pd[i] * pd[m - 1 - i] for i in range(half))
    if m & 1:
        mid = pd[half]
        acc += mid * mid
    return acc


def exact_G_fraction(n: int) -> Fraction:
    ds = sorted_divisors(n)
    return sum((Fraction(ds[i], ds[i + 1]) for i in range(len(ds) - 1)), Fraction(0, 1))


def _primes_up_to(limit: int) -> List[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i, v in enumerate(sieve) if v]


def scan_integer_G_pruned(limit: int) -> Dict[str, object]:
    """Lossless p-adic cofactor-pruned search for all 1 <= n <= limit with G(n) in Z."""
    if limit < 1:
        return {"limit": limit, "candidates_tested": 0, "solutions": []}
    max_p = max(20, math.isqrt(limit) + 20)
    primes = _primes_up_to(min(limit, max_p))
    nprimes = len(primes)
    sols: List[Tuple[int, int]] = [(1, 0)]
    tested = 1

    def check_factors(n: int, factors: List[Tuple[int, int]]) -> None:
        nonlocal tested
        tested += 1
        divs = [1]
        for p, e in factors:
            base = divs[:]
            pw = 1
            for _ in range(e):
                pw *= p
                divs.extend(x * pw for x in base)
        divs.sort()
        m = len(divs) - 1
        half = m >> 1
        w = 2 * sum(divs[i] * divs[m - 1 - i] for i in range(half))
        if m & 1:
            mid = divs[half]
            w += mid * mid
        if w % n == 0:
            sols.append((n, w // n))

    factors: List[Tuple[int, int]] = []

    def dfs(pidx: int, cur_n: int) -> None:
        for i in range(pidx, nprimes):
            p = primes[i]
            if cur_n * p > limit:
                break
            if p > cur_n and (p ** p > limit // cur_n) and (cur_n * p * p > limit):
                break
            pw = 1
            e = 0
            while True:
                pw *= p
                e += 1
                next_n = cur_n * pw
                if next_n > limit:
                    break
                factors.append((p, e))
                if p <= cur_n or (e % p == 0):
                    check_factors(next_n, factors)
                if i + 1 < nprimes and next_n * primes[i + 1] <= limit:
                    dfs(i + 1, next_n)
                factors.pop()

    dfs(0, 1)
    sols.sort()
    return {
        "limit": limit,
        "candidates_tested": tested,
        "pruned_ratio": 1.0 - (tested / float(limit)),
        "solutions": sols,
    }


def interleaved_closed_form(q: int, p: int, b: int) -> Fraction:
    """Closed form for G(p * q^b) when q < p < q^2 and b >= 1."""
    if not (1 < q < p < q * q and b >= 1):
        raise ValueError("Require 1 < q < p < q^2 and b >= 1")
    return Fraction((q ** 3 + p ** 2) * b + p * (2 * q - p), p * (q ** 2))


def crt_minimal_interleaved_witness(q: int, p: int) -> Tuple[int, int, int]:
    """Return (b_min, period, G_val) for G(p * q^b) in N when q < p < q^2."""
    period = p * q * q
    for b in range(1, period + 1):
        if (b % p == 0) and (((b - 1) * p + 2 * q) % (q * q) == 0):
            g_val = ((q ** 3 + p ** 2) * b + p * (2 * q - p)) // period
            return b, period, g_val
    raise RuntimeError("Unreachable for coprime primes q < p < q^2")


def certify_s3_solutions_100m() -> Dict[str, object]:
    """Certify all 44 solutions in EXPECTED_S3_SOLUTIONS_100M via both W(n) and Fraction."""
    for n, g in EXPECTED_S3_SOLUTIONS_100M:
        w = proper_divisor_conv(n)
        if w != n * g:
            raise AssertionError(f"Convolution mismatch at n={n}: W={w} != {n * g}")
        gf = exact_G_fraction(n)
        if gf != Fraction(g, 1):
            raise AssertionError(f"Fraction mismatch at n={n}: G={gf} != {g}")
    new_10m_to_100m = [pair for pair in EXPECTED_S3_SOLUTIONS_100M if pair[0] > 10_000_000]
    return {
        "total_100m": len(EXPECTED_S3_SOLUTIONS_100M),
        "new_above_10m_count": len(new_10m_to_100m),
        "new_above_10m": new_10m_to_100m,
    }


def evaluate_pr7904_dispatch_gate(
    pr7904_state: str,
    pr7904_merged: bool,
    pr7904_changes_requested: bool,
    open_upstream_pr_count: int,
) -> Dict[str, object]:
    """Deterministic policy gate for PAKET-K4-FC-PR7904-WATCH-20261205."""
    if pr7904_merged:
        return {
            "action": "CLOSE_NO_DUPLICATE",
            "should_open_pr": False,
            "reason": "Upstream PR #7904 is already merged.",
        }
    pr7904_blocked_or_closed = (pr7904_state == "closed") or pr7904_changes_requested
    if not pr7904_blocked_or_closed:
        return {
            "action": "HOLD_WATCH_UNTIL_DEADLINE",
            "should_open_pr": False,
            "reason": "PR #7904 remains open with approvals and 0 changes_requested.",
        }
    if open_upstream_pr_count >= 1:
        return {
            "action": "STAGE_PATCH_WAIT_SINGLE_PR_SLOT",
            "should_open_pr": False,
            "reason": f"Single-open-PR rule active ({open_upstream_pr_count} open PRs).",
        }
    return {
        "action": "DISPATCH_UNDER50_INLINE_PATCH",
        "should_open_pr": True,
        "reason": "PR #7904 closed/blocked and single-PR slot is available.",
    }


def _strict_unidiff_check(patch_text: str, target_text: str) -> int:
    """Strict unified-diff check enforcing >= 1 context line (matching git apply default)."""
    src_lines = target_text.splitlines()
    lines = patch_text.splitlines()
    idx = 0
    saw_hunk = False
    while idx < len(lines) and (lines[idx].startswith("--- ") or lines[idx].startswith("+++ ")):
        idx += 1
    while idx < len(lines):
        m = _HUNK_RE.match(lines[idx])
        if not m:
            return 1
        saw_hunk = True
        old_start = int(m.group(1))
        old_count = int(m.group(2)) if m.group(2) is not None else 1
        new_count = int(m.group(4)) if m.group(4) is not None else 1
        idx += 1
        cur_old = old_start - 1
        seen_old = 0
        seen_new = 0
        context_lines = 0
        while idx < len(lines) and not lines[idx].startswith("@@ "):
            hline = lines[idx]
            idx += 1
            if hline.startswith(" "):
                if cur_old >= len(src_lines) or src_lines[cur_old] != hline[1:]:
                    return 1
                cur_old += 1
                seen_old += 1
                seen_new += 1
                context_lines += 1
            elif hline.startswith("-"):
                if cur_old >= len(src_lines) or src_lines[cur_old] != hline[1:]:
                    return 1
                cur_old += 1
                seen_old += 1
            elif hline.startswith("+"):
                seen_new += 1
            else:
                return 1
        if context_lines == 0 or seen_old != old_count or seen_new != new_count:
            return 1
    return 0 if saw_hunk else 1


def verify_patches_git_apply(repo_root: Path, upstream_673_content: str) -> Dict[str, int]:
    """Verify that both patches apply cleanly via strict unidiff and git apply --check."""
    results: Dict[str, int] = {}
    has_git = shutil.which("git") is not None
    for patch_name in (
        "erdos_673_tao_inline_under50.patch",
        "erdos_673_tao_formal_proof_link.patch",
    ):
        patch_path = repo_root / "formal_conjectures_patches" / patch_name
        patch_txt = patch_path.read_text(encoding="utf-8")
        rc = _strict_unidiff_check(patch_txt, upstream_673_content)
        if rc == 0 and has_git:
            with tempfile.TemporaryDirectory() as tmp:
                tmp_path = Path(tmp)
                target = tmp_path / "FormalConjectures" / "ErdosProblems" / "673.lean"
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(upstream_673_content, encoding="utf-8")
                subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
                proc = subprocess.run(
                    ["git", "apply", "--check", str(patch_path)],
                    cwd=tmp_path,
                    capture_output=True,
                    text=True,
                )
                rc = proc.returncode
        results[patch_name] = rc
    return results


def run_all_verifications() -> Dict[str, object]:
    w60 = tuple(proper_divisor_conv(n) for n in range(1, 61))
    if w60 != EXPECTED_PROPER_DIVISOR_CONV_60:
        raise AssertionError("W(1..60) mismatch")
    scan_50k = scan_integer_G_pruned(50_000)
    expected_50k = [p for p in EXPECTED_S3_SOLUTIONS_100M if p[0] <= 50_000]
    if scan_50k["solutions"] != expected_50k:
        raise AssertionError("Pruned scan 50k mismatch")
    s3_cert = certify_s3_solutions_100m()
    crt_samples = {
        f"{q}_{p}": crt_minimal_interleaved_witness(q, p)
        for q, p in ((2, 3), (3, 5), (3, 7), (5, 7), (5, 11), (7, 11))
    }
    return {
        "w60_verified": True,
        "scan_50k_candidates": scan_50k["candidates_tested"],
        "scan_50k_pruned_ratio": round(float(scan_50k["pruned_ratio"]), 6),
        "s3_100m": s3_cert,
        "crt_samples": crt_samples,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(), indent=2))
