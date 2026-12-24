#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""Monte Carlo Power and Type-I Error Calibration for WP1 Lemma-Clustered Sign-Flip Permutation (v1.7)."""
from __future__ import annotations

import json
import math

import numpy as np
from scipy.stats import binom, multivariate_normal, norm


def calibrate_latent_corr(p: float, target_rho: float) -> float:
    z = norm.ppf(p)
    target_p11 = target_rho * p * (1.0 - p) + p * p
    lo, hi = 0.0, 0.9999
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        if multivariate_normal.cdf([z, z], [0.0, 0.0], [[1.0, mid], [mid, 1.0]]) < target_p11:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def run_calibration(seed: int = 20261224, n_sims: int = 2000, n_flips: int = 1000, k_trials: int = 3) -> dict:
    rng = np.random.default_rng(seed)
    cells = []
    for n_lemmas in (80, 100):
        for rho in (0.3, 0.5, 0.7):
            r_a = calibrate_latent_corr(0.30, rho)
            for delta in (0.00, 0.10, 0.12, 0.15):
                p_b = 0.30 + delta
                r_b = calibrate_latent_corr(p_b, rho)
                thr_a, thr_b = norm.ppf(0.70), norm.ppf(1.0 - p_b)
                u_sh = rng.standard_normal((n_sims, n_lemmas, 1))
                u_a = math.sqrt(0.5) * u_sh + math.sqrt(0.5) * rng.standard_normal((n_sims, n_lemmas, 1))
                u_b = math.sqrt(0.5) * u_sh + math.sqrt(0.5) * rng.standard_normal((n_sims, n_lemmas, 1))
                y_a = (math.sqrt(r_a) * u_a + math.sqrt(1.0 - r_a) * rng.standard_normal((n_sims, n_lemmas, k_trials)) > thr_a).astype(np.float64)
                y_b = (math.sqrt(r_b) * u_b + math.sqrt(1.0 - r_b) * rng.standard_normal((n_sims, n_lemmas, k_trials)) > thr_b).astype(np.float64)
                d = y_b.mean(axis=2) - y_a.mean(axis=2)
                obs = np.abs(d.sum(axis=1))
                signs = rng.choice((-1.0, 1.0), size=(n_flips, n_lemmas))
                perm = np.abs(d @ signs.T)
                pvals = (1.0 + np.sum(perm >= obs[:, None] - 1e-12, axis=1)) / (1.0 + n_flips)
                power_sf = float(np.mean(pvals < 0.05))
                bt = np.sum((y_a == 0) & (y_b == 1), axis=(1, 2))
                ct = np.sum((y_a == 1) & (y_b == 0), axis=(1, 2))
                nt = bt + ct
                mn = np.minimum(bt, ct)
                p_naive = np.where(nt > 0, np.minimum(1.0, 2.0 * binom.cdf(mn, nt, 0.5)), 1.0)
                naive_rej = float(np.mean(p_naive < 0.05))
                cells.append(
                    {
                        "n_lemmas": n_lemmas,
                        "trials_per_arm": k_trials,
                        "total_matched_runs": 2 * k_trials * n_lemmas,
                        "icc_rho_bps": int(round(rho * 10000)),
                        "true_effect_delta_bps": int(round(delta * 10000)),
                        "clustered_signflip_reject_rate_bps": int(round(power_sf * 10000)),
                        "naive_unclustered_mcnemar_reject_rate_bps": int(round(naive_rej * 10000)),
                    }
                )
    return {
        "simulation_version": "wp1.power_calibration.v1_7",
        "rng_seed": seed,
        "monte_carlo_replicates_per_cell": n_sims,
        "sign_flip_permutations_per_replicate": n_flips,
        "cells": cells,
    }


if __name__ == "__main__":
    print(json.dumps(run_calibration(), indent=2))
