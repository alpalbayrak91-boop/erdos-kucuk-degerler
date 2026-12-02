#!/usr/bin/env python3
"""KONU-4-ONCU-ARGE-VITRIN | IS-GUNDEM-08 | Paket: PKT-KEREMP309-20261202-SCHLAFLI-CODA-TRANSFER
Yontem Transferi: Erdos 503 Schlafli Sifir-Toplamli Hiperduzlem Izometrisinin
(Erdos503.isometry_zero_sum) Aitchison Kompozisyonel Veri Analizine (CoDA clr -> ilr)
ve Merkezlilestirilmis Artik Vendi Spektral Cekirdeklerine (BLG-8EDEF30A) Aktarimi.

Para birimi kurali: Yalniz USD (0.0000 USD), sifir ASCII-36 (chr(36) == 0).
"""
from __future__ import annotations

import json
import math
import time
from typing import Dict, List, Sequence, Tuple


def schlafli_shift_parameter(n: int) -> float:
    """Returns t = (1 + sqrt(n + 1)) / n satisfying n * t^2 - 2 * t = 1."""
    if n < 1:
        raise ValueError("n must be >= 1")
    return (1.0 + math.sqrt(float(n + 1))) / float(n)


def aitchison_clr(composition: Sequence[float]) -> List[float]:
    """Computes centered log-ratio (clr) vector v in H_0 subset R^(n+1) with sum(v) = 0."""
    if len(composition) < 2:
        raise ValueError("composition must have at least 2 parts")
    logs = [math.log(float(x)) for x in composition]
    mean_log = sum(logs) / float(len(logs))
    return [x - mean_log for x in logs]


def schlafli_forward_isometry(v_zero_sum: Sequence[float]) -> List[float]:
    """Maps v in H_0 subset R^(n+1) to w in R^n in O(n) additions: w_i = v_i + t * v_n."""
    m = len(v_zero_sum)
    if m < 2:
        raise ValueError("zero-sum vector must have length >= 2")
    n = m - 1
    t = schlafli_shift_parameter(n)
    vn = float(v_zero_sum[n])
    return [float(v_zero_sum[i]) + t * vn for i in range(n)]


def schlafli_inverse_isometry(w: Sequence[float]) -> List[float]:
    """Recovers v in H_0 subset R^(n+1) from w in R^n in O(n) operations."""
    n = len(w)
    if n < 1:
        raise ValueError("w must have length >= 1")
    s = math.sqrt(float(n + 1))
    t = (1.0 + s) / float(n)
    sum_w = sum(float(x) for x in w)
    vn = sum_w / s
    v = [float(w[i]) - t * vn for i in range(n)]
    v.append(vn)
    return v


def helmert_ilr(v_zero_sum: Sequence[float]) -> List[float]:
    """Standard Egozcue (2003) Helmert isometric log-ratio (ilr) transformation in O(n^2)."""
    m = len(v_zero_sum)
    n = m - 1
    out: List[float] = []
    for j in range(1, n + 1):
        prefix_sum = sum(float(v_zero_sum[k]) for k in range(j))
        val = (prefix_sum - float(j) * float(v_zero_sum[j])) / math.sqrt(float(j * (j + 1)))
        out.append(val)
    return out


def dot_product(u: Sequence[float], v: Sequence[float]) -> float:
    return sum(float(a) * float(b) for a, b in zip(u, v))


def covariance_frobenius_and_trace(samples: Sequence[Sequence[float]]) -> Dict[str, float]:
    """Computes trace, Frobenius norm squared, and Collision Vendi VS_2 of sample covariance."""
    n_samples = len(samples)
    dim = len(samples[0])
    mean = [sum(samples[i][j] for i in range(n_samples)) / float(n_samples) for j in range(dim)]
    centered = [[samples[i][j] - mean[j] for j in range(dim)] for i in range(n_samples)]
    cov = [[0.0] * dim for _ in range(dim)]
    for row in centered:
        for a in range(dim):
            ra = row[a]
            for b in range(dim):
                cov[a][b] += (ra * row[b]) / float(n_samples)
    tr = sum(cov[a][a] for a in range(dim))
    frob_sq = sum(cov[a][b] * cov[a][b] for a in range(dim) for b in range(dim))
    vs2 = (tr * tr) / frob_sq if frob_sq > 0 else 0.0
    return {"dim": float(dim), "trace": tr, "frob_sq": frob_sq, "vs2": vs2}


MACRO_SECTOR_COMPOSITIONS_4PART: Dict[str, Tuple[float, float, float, float]] = {
    # 4-part GDP composition (Agriculture, Manufacturing, Non-Mfg Industry, Services) shares
    # Here n + 1 = 4 -> n = 3, where Schlafli parameter t = (1 + sqrt(4))/3 = 1 is purely integer!
    "TUR_2023": (0.062, 0.221, 0.089, 0.628),
    "USA_2023": (0.009, 0.103, 0.076, 0.812),
    "DEU_2023": (0.009, 0.201, 0.081, 0.709),
    "JPN_2023": (0.010, 0.192, 0.078, 0.720),
    "KOR_2023": (0.016, 0.256, 0.074, 0.654),
    "CHN_2023": (0.071, 0.262, 0.121, 0.546),
    "IND_2023": (0.166, 0.143, 0.133, 0.558),
    "BRA_2023": (0.062, 0.133, 0.115, 0.690),
}


def run_method_transfer_experiment() -> Dict[str, object]:
    """Runs the Erdos 503 -> CoDA & Vendi method transfer benchmark on 4-part and high-dim simplices."""
    countries = list(MACRO_SECTOR_COMPOSITIONS_4PART.keys())
    clr_vectors = [aitchison_clr(MACRO_SECTOR_COMPOSITIONS_4PART[c]) for c in countries]
    schlafli_vectors = [schlafli_forward_isometry(v) for v in clr_vectors]
    helmert_vectors = [helmert_ilr(v) for v in clr_vectors]

    max_inner_err = 0.0
    max_dist_err = 0.0
    max_inv_err = 0.0
    for i in range(len(countries)):
        rec = schlafli_inverse_isometry(schlafli_vectors[i])
        inv_err = max(abs(rec[a] - clr_vectors[i][a]) for a in range(4))
        max_inv_err = max(max_inv_err, inv_err)
        for j in range(len(countries)):
            ip_clr = dot_product(clr_vectors[i], clr_vectors[j])
            ip_sch = dot_product(schlafli_vectors[i], schlafli_vectors[j])
            max_inner_err = max(max_inner_err, abs(ip_clr - ip_sch))
            d_clr = math.sqrt(max(0.0, dot_product(
                [clr_vectors[i][a] - clr_vectors[j][a] for a in range(4)],
                [clr_vectors[i][a] - clr_vectors[j][a] for a in range(4)],
            )))
            d_sch = math.sqrt(max(0.0, dot_product(
                [schlafli_vectors[i][a] - schlafli_vectors[j][a] for a in range(3)],
                [schlafli_vectors[i][a] - schlafli_vectors[j][a] for a in range(3)],
            )))
            max_dist_err = max(max_dist_err, abs(d_clr - d_sch))

    cov_clr = covariance_frobenius_and_trace(clr_vectors)
    cov_sch = covariance_frobenius_and_trace(schlafli_vectors)
    cov_hlm = covariance_frobenius_and_trace(helmert_vectors)

    # Complexity & timing scaling across dimensions n in {3, 8, 24, 99, 255}
    scaling_rows: List[Dict[str, object]] = []
    for n in (3, 8, 24, 99, 255):
        v = [math.sin(float(k + 1) * 0.73) for k in range(n)]
        v.append(-sum(v))
        t0 = time.perf_counter()
        for _ in range(400):
            w_s = schlafli_forward_isometry(v)
        dt_sch = time.perf_counter() - t0
        t1 = time.perf_counter()
        for _ in range(400):
            w_h = helmert_ilr(v)
        dt_hlm = time.perf_counter() - t1
        nrm_err = abs(dot_product(v, v) - dot_product(w_s, w_s))
        scaling_rows.append({
            "n_dim": n,
            "t_param": round(schlafli_shift_parameter(n), 6),
            "rational_t": (int(round(math.sqrt(n + 1))) ** 2 == n + 1),
            "norm_isometry_error": nrm_err,
            "schlafli_400_calls_ms": round(dt_sch * 1000.0, 3),
            "helmert_400_calls_ms": round(dt_hlm * 1000.0, 3),
            "speedup_ratio": round(dt_hlm / max(dt_sch, 1e-9), 2),
        })

    return {
        "package_code": "PKT-KEREMP309-20261202-SCHLAFLI-CODA-TRANSFER",
        "cost_usd": "0.0000 USD",
        "macro_8country_4part_audit": {
            "country_count": len(countries),
            "max_inner_product_error": max_inner_err,
            "max_aitchison_distance_error": max_dist_err,
            "max_inverse_reconstruction_error": max_inv_err,
            "cov_clr_4x4_singular": {
                "trace": round(cov_clr["trace"], 8),
                "frob_sq": round(cov_clr["frob_sq"], 8),
                "vs2_collision": round(cov_clr["vs2"], 8),
            },
            "cov_schlafli_3x3_full_rank": {
                "trace": round(cov_sch["trace"], 8),
                "frob_sq": round(cov_sch["frob_sq"], 8),
                "vs2_collision": round(cov_sch["vs2"], 8),
            },
            "cov_helmert_3x3_full_rank": {
                "trace": round(cov_hlm["trace"], 8),
                "frob_sq": round(cov_hlm["frob_sq"], 8),
                "vs2_collision": round(cov_hlm["vs2"], 8),
            },
        },
        "dimension_scaling_audit": scaling_rows,
    }


if __name__ == "__main__":
    print(json.dumps(run_method_transfer_experiment(), indent=2, ensure_ascii=False))
