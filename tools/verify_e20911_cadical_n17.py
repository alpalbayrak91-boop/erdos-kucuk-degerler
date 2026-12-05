#!/usr/bin/env python3
"""CaDiCaL SAT verifier for E20911 / E25087 finite non-existence up to n=17."""
from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
from typing import Dict, Iterator, List, Tuple


@dataclass(frozen=True)
class SatPartitionResult:
    n: int
    partition: Tuple[int, ...]
    status: str
    elapsed_sec: float
    num_vars: int
    num_clauses: int


def partitions_min_part(m: int, min_part: int = 5) -> Iterator[Tuple[int, ...]]:
    if m == 0:
        yield ()
        return
    if m < min_part:
        return
    for p in range(min_part, m + 1):
        for rest in partitions_min_part(m - p, p):
            yield (p,) + rest


def build_sigma(n: int, parts: Tuple[int, ...]) -> Tuple[List[int], List[int]]:
    sigma = [0] * n
    cur = 1
    for length in parts:
        for i in range(length):
            sigma[cur + i] = cur + ((i + 1) % length)
        cur += length
    inv = [0] * n
    for x in range(n):
        inv[sigma[x]] = x
    return sigma, inv


def solve_partition_cadical(
    n: int,
    parts: Tuple[int, ...],
    *,
    timeout_sec: int = 60,
    cadical_bin: str = "cadical",
) -> SatPartitionResult:
    if shutil.which(cadical_bin) is None:
        raise RuntimeError(f"SAT solver binary not found: {cadical_bin}")
    sigma, inv = build_sigma(n, parts)

    def var(a: int, b: int, v: int) -> int:
        return 1 + (a * n + b) * n + v

    nvars = n * n * n
    clauses: List[List[int]] = []

    for a in range(n):
        for b in range(n):
            clauses.append([var(a, b, v) for v in range(n)])
            for v1 in range(n):
                for v2 in range(v1 + 1, n):
                    clauses.append([-var(a, b, v1), -var(a, b, v2)])

    for b in range(n):
        for v in range(n):
            clauses.append([var(a, b, v) for a in range(n)])
            for a1 in range(n):
                for a2 in range(a1 + 1, n):
                    clauses.append([-var(a1, b, v), -var(a2, b, v)])

    for a in range(n):
        clauses.append([var(a, a, 0)])
        clauses.append([var(a, 0, a)])
        clauses.append([var(0, a, inv[a])])

    for z in range(n):
        for x in range(n):
            sx = sigma[x]
            for u in range(n):
                vz = -var(z, x, u)
                for w in range(n):
                    clauses.append([vz, -var(u, x, w), var(w, z, sx)])
                    clauses.append([vz, -var(w, z, sx), var(u, x, w)])

    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        cnf_path = f.name
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")

    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [cadical_bin, "-q", cnf_path],
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
        dt = time.perf_counter() - t0
        status = "SAT" if proc.returncode == 10 else ("UNSAT" if proc.returncode == 20 else f"RC_{proc.returncode}")
    except subprocess.TimeoutExpired:
        dt = time.perf_counter() - t0
        status = "TIMEOUT"
    finally:
        if os.path.exists(cnf_path):
            os.unlink(cnf_path)

    return SatPartitionResult(
        n=n,
        partition=parts,
        status=status,
        elapsed_sec=dt,
        num_vars=nvars,
        num_clauses=len(clauses),
    )


def verify_range(min_n: int = 2, max_n: int = 17, *, min_part: int = 5, timeout_sec: int = 60) -> Dict[int, List[SatPartitionResult]]:
    out: Dict[int, List[SatPartitionResult]] = {}
    for n in range(min_n, max_n + 1):
        parts_list = list(partitions_min_part(n - 1, min_part=min_part))
        out[n] = [solve_partition_cadical(n, p, timeout_sec=timeout_sec) for p in parts_list]
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--min-n", type=int, default=2)
    ap.add_argument("--max-n", type=int, default=16)
    ap.add_argument("--min-part", type=int, default=5)
    ap.add_argument("--timeout", type=int, default=60)
    args = ap.parse_args()
    results = verify_range(args.min_n, args.max_n, min_part=args.min_part, timeout_sec=args.timeout)
    for n, rows in results.items():
        all_unsat = all(r.status == "UNSAT" for r in rows)
        tot = sum(r.elapsed_sec for r in rows)
        print(f"n={n:2d} | parts(min={args.min_part})={len(rows)} | all_unsat={all_unsat} | solver_sec={tot:.4f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
