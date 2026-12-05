#!/usr/bin/env python3
"""
STRAT-3C472BFFAE: High-Statistics Rademacher Structured-Matrix SVD & Spielman-Teng Tail Benchmark
(n=64 M=1000, n=128 M=500 across iid/symmetric/Toeplitz/circulant + prime/composite circulant probe)
Reference: Shuyang Gong (2026), arXiv:2612.05941v1; OEIS A144926.
"""
import json
import math
import time
import hashlib
from pathlib import Path
import numpy as np
from scipy.linalg import toeplitz as scipy_toeplitz

SEED = 20261205
X_GRID = [0.01, 0.05, 0.1, 0.2, 0.3, 0.5, 0.75, 1.0, 1.5, 2.0]
SINGULAR_TOL = 1e-10


def gen_rademacher_matrix(rng: np.random.Generator, ensemble: str, n: int) -> np.ndarray:
    if ensemble == "iid":
        return rng.choice((-1.0, 1.0), size=(n, n))
    elif ensemble == "symmetric":
        upper = rng.choice((-1.0, 1.0), size=(n, n))
        A = np.triu(upper) + np.triu(upper, 1).T
        return A
    elif ensemble == "toeplitz":
        col = rng.choice((-1.0, 1.0), size=n)
        row = np.empty(n, dtype=np.float64)
        row[0] = col[0]
        row[1:] = rng.choice((-1.0, 1.0), size=n - 1)
        return scipy_toeplitz(col, row)
    elif ensemble == "circulant":
        c = rng.choice((-1.0, 1.0), size=n)
        idx = (np.arange(n)[None, :] - np.arange(n)[:, None]) % n
        return c[idx]
    else:
        raise ValueError(f"Unknown ensemble: {ensemble}")


def summarize_ensemble(rng: np.random.Generator, ensemble: str, n: int, M: int) -> dict:
    t0 = time.perf_counter()
    smin_arr = np.empty(M, dtype=np.float64)
    smax_arr = np.empty(M, dtype=np.float64)
    max_fft_svd_err = 0.0

    for m in range(M):
        A = gen_rademacher_matrix(rng, ensemble, n)
        sv = np.linalg.svd(A, compute_uv=False)
        smax_arr[m] = float(sv[0])
        smin_arr[m] = float(sv[-1])
        if ensemble == "circulant" and m < 25:
            fft_sv = np.sort(np.abs(np.fft.fft(A[0])))[::-1]
            err = float(np.max(np.abs(sv - fft_sv)))
            if err > max_fft_svd_err:
                max_fft_svd_err = err

    elapsed = time.perf_counter() - t0
    scaled = math.sqrt(n) * smin_arr
    singular_mask = smin_arr < SINGULAR_TOL
    singular_count = int(np.sum(singular_mask))

    tail_cdf = {}
    max_excess = -1e9
    argmax_x = None
    for x in X_GRID:
        p = float(np.mean(scaled <= x))
        tail_cdf[str(x)] = round(p, 6)
        excess = p - x
        if excess > max_excess:
            max_excess = excess
            argmax_x = x

    nonsing = ~singular_mask
    if np.any(nonsing):
        cond = smax_arr[nonsing] / smin_arr[nonsing]
        cond_stats = {
            "median": round(float(np.median(cond)), 4),
            "p90": round(float(np.percentile(cond, 90)), 4),
            "p95": round(float(np.percentile(cond, 95)), 4),
        }
    else:
        cond_stats = {"median": None, "p90": None, "p95": None}

    res = {
        "ensemble": ensemble,
        "n": n,
        "M": M,
        "elapsed_sec": round(elapsed, 4),
        "singular_count": singular_count,
        "singular_rate": round(singular_count / M, 6),
        "sqrt_n_smin": {
            "mean": round(float(np.mean(scaled)), 6),
            "std": round(float(np.std(scaled, ddof=1)), 6),
            "min": round(float(np.min(scaled)), 6),
            "p05": round(float(np.percentile(scaled, 5)), 6),
            "p10": round(float(np.percentile(scaled, 10)), 6),
            "p25": round(float(np.percentile(scaled, 25)), 6),
            "median": round(float(np.median(scaled)), 6),
            "p75": round(float(np.percentile(scaled, 75)), 6),
            "p90": round(float(np.percentile(scaled, 90)), 6),
            "p95": round(float(np.percentile(scaled, 95)), 6),
            "max": round(float(np.max(scaled)), 6),
        },
        "smax_div_sqrt_n": {
            "mean": round(float(np.mean(smax_arr) / math.sqrt(n)), 6),
            "median": round(float(np.median(smax_arr) / math.sqrt(n)), 6),
            "max": round(float(np.max(smax_arr) / math.sqrt(n)), 6),
        },
        "condition_number_nonsingular": cond_stats,
        "spielman_teng_tail_cdf": tail_cdf,
        "max_excess_over_x": round(float(max_excess), 6),
        "argmax_x": argmax_x,
    }
    if ensemble == "circulant":
        res["max_fft_vs_svd_abs_err_first25"] = float(f"{max_fft_svd_err:.3e}")
    return res


def exact_s_circ_check(max_n: int = 12) -> list:
    rows = []
    for n in range(1, max_n + 1):
        singular = 0
        for mask in range(1 << n):
            c = np.array([1.0 if (mask >> k) & 1 else -1.0 for k in range(n)])
            eig = np.fft.fft(c)
            if np.min(np.abs(eig)) < 1e-9:
                singular += 1
        is_prime = n >= 2 and all(n % d != 0 for d in range(2, int(n**0.5) + 1))
        is_odd_prime = is_prime and (n % 2 == 1)
        proper_divs = [d for d in range(1, n) if n % d == 0]
        max_div_lb = max((1 << d for d in proper_divs), default=0)
        even_binom_lb = math.comb(n, n // 2) if n % 2 == 0 else None

        assert (singular == 2) == is_odd_prime, f"Dichotomy failed at n={n}: {singular}"
        if proper_divs:
            assert singular >= max_div_lb, f"Divisor LB failed at n={n}"
        if even_binom_lb is not None:
            assert singular >= even_binom_lb, f"Even binom LB failed at n={n}"

        rows.append({
            "n": n,
            "S_circ": singular,
            "is_odd_prime": is_odd_prime,
            "max_proper_divisor_2pow_lb": max_div_lb,
            "even_central_binom_lb": even_binom_lb,
        })
    return rows


def main():
    rng = np.random.default_rng(SEED)
    out = {
        "paket_kodu": "STRAT-3C472BFFAE",
        "konu": "KONU-4-ONCU-ARGE-VITRIN",
        "reference": "https://arxiv.org/abs/2612.05941v1",
        "oeis_ref": "A144926",
        "numpy_version": np.__version__,
        "seed": SEED,
        "main_svd_benchmarks": [],
        "arithmetic_phase_probe": [],
        "exact_s_circ_n1_to_12": exact_s_circ_check(12),
    }

    for n, M in [(64, 1000), (128, 500)]:
        for ens in ["iid", "symmetric", "toeplitz", "circulant"]:
            r = summarize_ensemble(rng, ens, n, M)
            out["main_svd_benchmarks"].append(r)

    for n, M in [(61, 1000), (63, 1000), (125, 500), (127, 500)]:
        for ens in ["toeplitz", "circulant"]:
            r = summarize_ensemble(rng, ens, n, M)
            out["arithmetic_phase_probe"].append(r)

    out_path = Path("data/strat_3c472bffae_svd_n64_n128.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(out, indent=2)
    out_path.write_text(raw, encoding="utf-8")
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(f"SAVED {out_path} ({len(raw)} bytes, sha256={sha})")


if __name__ == "__main__":
    main()
