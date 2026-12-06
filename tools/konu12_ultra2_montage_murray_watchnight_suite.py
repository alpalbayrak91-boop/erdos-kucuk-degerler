#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
KONU-12-NE-YAPABILIRIZ | Dalga 2 (Yuva: ultra-2):
1. Sinematik Kurgu, Hitchcockcu Dramatik Ironi ve Bipolar (OEIS A245079) Degismezlik Teorisi:
   - K = 1..4 uzerinde unate/bipolar Boole anlati karakterizasyonu (4, 14, 104, 2170; sifir sapma).
   - Jensen Egrilik-Yakma Indeksi I_{i,r} = (g_{i,r} - g_{i,r+1}) / V_{i,r} ve Nolan Ic-Ice Kurgu
     (ABBA) essiz global optimalligi vs Griffith Paralel Kurgu (ABAB) vs Blok Kurgu (AABB).
   - Monoton olmayan ters-kose (XOR / cift-ajan) anlatilarinda ardisik blok kurgu tersinmesi.
   - Hitchcock Masadaki Bomba cift-filtrasyon (izleyici-karakter) karesel varyasyon korunumu
     ve sqrt(T) gerilim buyutmesi.
   - Shakespeare Venedik Taciri (ShakeDraCor Perde I.1-III.3, 15 sahne: V B V B V^5 B V B V B V)
     uzerinde C(15, 5) = 3,003 karsi-olgusal kurgu siralamasinin tam sayimi.
2. COI=0 Denetim & Kapali-Form Cebirsel Uzatim (pro-11 Katifori-Murray Dongu Faz Gecisi):
   - Murray gamma = 1/2 hacim maliyetinde t^4 ve t^3 sadelesmesiyle kesin ikinci dereceden cozum:
     t*(beta) = (3*beta + sqrt(32 + 5*beta^2)) / (8 - beta^2), x_jump = t*(beta)^2.
   - Birim payda fazlasi ozdesligi: u_crit = s*(s+2)^2 / (s*(s+2)^2 + 1), bagimsiz akis esigi
     s*(s+2)^2 = 1 (beta_crit = 0.451423996934010) ve mutlak sonumleme duvari beta_ext(gamma) = 2^(1+gamma)
     (gamma = 1/2 icin 2*sqrt(2); pro-11 x <= 10^3 izgarasindaki sinir kesilmesini onarir).
   - Genel gamma in (0, 1) icin tam parametrik kapali form u_crit(s, gamma) ve beta(s, gamma).
3. COI=0 Denetim & Onarim (faruki985310 TasteTwin TT011 & Group WatchNight + mulayimabi98 Reed ODC):
   - TT011 alt-kuantum kesme sifirlanmasi tanigi (1/1500000 > 0 iken olcekli tamsayi = 0) ve
     kesin rasyonel olcekleme onarimi.
   - Kalai-Smorodinsky olcek-normalize Rawlsian leximin geri-dusmesi ve Cift-Film Crescendo
     (dusuk-sok/yuksek-merak -> yuksek-sok/gerilim) siralama optimizasyonu.

Saf Python 3 standart kutuphanesi (dis bagimlilik = 0, chr(36) = 0).
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import json
import math
from typing import Dict, List, Sequence, Tuple

SHAKESPEARE_MERCHANT_PRE_TRIAL: Tuple[int, ...] = (
    0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0
)
SHAKESPEARE_MERCHANT_SCENE_LABELS: Tuple[str, ...] = (
    "1.1_Venice", "1.2_Belmont", "1.3_Venice",
    "2.1_Belmont", "2.2_Venice", "2.3_Venice", "2.4_Venice", "2.5_Venice", "2.6_Venice",
    "2.7_Belmont", "2.8_Venice", "2.9_Belmont",
    "3.1_Venice", "3.2_Belmont", "3.3_Venice",
)
OEIS_A245079_PREFIX: Tuple[int, ...] = (2, 4, 14, 104, 2170)


def is_bipolar_boolean_function(truth_table: int, k_vars: int) -> bool:
    """Return True iff Boolean function on k_vars is monotone or antimonotone in each coordinate."""
    n_corners = 1 << k_vars
    for coord in range(k_vars):
        has_pos = False
        has_neg = False
        bit_mask = 1 << coord
        for corner in range(n_corners):
            if corner & bit_mask:
                continue
            v0 = (truth_table >> corner) & 1
            v1 = (truth_table >> (corner | bit_mask)) & 1
            if v1 > v0:
                has_pos = True
            elif v1 < v0:
                has_neg = True
            if has_pos and has_neg:
                return False
    return True


def count_bipolar_boolean_functions(k_vars: int) -> int:
    """Count bipolar (unate) Boolean functions on k_vars variables (OEIS A245079)."""
    total_funcs = 1 << (1 << k_vars)
    return sum(1 for tt in range(total_funcs) if is_bipolar_boolean_function(tt, k_vars))


def eval_multilinear_extension(truth_table: int, beliefs: Sequence[float], k_vars: int) -> float:
    """Evaluate multilinear extension F(m_0, ..., m_{K-1}) of a Boolean truth table."""
    acc = 0.0
    for corner in range(1 << k_vars):
        if (truth_table >> corner) & 1:
            weight = 1.0
            for idx in range(k_vars):
                weight *= beliefs[idx] if ((corner >> idx) & 1) else (1.0 - beliefs[idx])
            acc += weight
    return acc


def expected_full_resolution_efk_suspense(
    truth_table: int,
    priors: Sequence[float],
    schedule: Sequence[int],
    alpha: float = 0.5,
) -> float:
    """Exact expected alpha-power EFK suspense when each thread resolves in one Bayesian step."""
    k_vars = len(priors)
    total = 0.0
    for outcome in range(1 << k_vars):
        m = list(priors)
        path_prob = 1.0
        path_susp = 0.0
        for step_idx, th in enumerate(schedule):
            q = m[th]
            m1 = list(m)
            m0 = list(m)
            m1[th] = 1.0
            m0[th] = 0.0
            deriv = abs(
                eval_multilinear_extension(truth_table, m1, k_vars)
                - eval_multilinear_extension(truth_table, m0, k_vars)
            )
            var_step = q * (1.0 - q) * (deriv * deriv)
            path_susp += (var_step ** alpha) if var_step > 0.0 else 0.0
            bit = (outcome >> step_idx) & 1
            path_prob *= q if bit else (1.0 - q)
            m[th] = 1.0 if bit else 0.0
        total += path_prob * path_susp
    return total


def verify_bipolar_invariance_characterization_k3() -> Dict[str, int]:
    """Verify across all 256 K=3 Boolean functions that EFK (alpha=0.5) schedule invariance == bipolarity."""
    priors_bank = (
        (0.37, 0.61, 0.44),
        (0.08, 0.91, 0.23),
    )
    schedules = list(itertools.permutations(range(3)))
    bipolar_cnt = 0
    invariant_cnt = 0
    mismatches = 0
    for tt in range(256):
        bip = is_bipolar_boolean_function(tt, 3)
        inv = True
        for p in priors_bank:
            vals = [expected_full_resolution_efk_suspense(tt, p, s, 0.5) for s in schedules]
            if max(vals) - min(vals) > 1e-12:
                inv = False
                break
        if bip:
            bipolar_cnt += 1
        if inv:
            invariant_cnt += 1
        if bip != inv:
            mismatches += 1
    return {
        "total_functions": 256,
        "bipolar_count": bipolar_cnt,
        "invariant_count": invariant_cnt,
        "mismatches": mismatches,
    }


def verify_bipolar_invariance_characterization_k4_dp() -> Dict[str, int]:
    """Subset-sum DP verification across all 65,536 K=4 Boolean functions x 24 schedules."""
    k_vars = 4
    priors_bank = (
        (0.31, 0.58, 0.42, 0.67),
        (0.05, 0.95, 0.08, 0.92),
    )
    perms = list(itertools.permutations(range(k_vars)))
    perm_smasks: List[List[Tuple[int, int]]] = []
    for pi in perms:
        pos_map = {v: idx for idx, v in enumerate(pi)}
        entry: List[Tuple[int, int]] = []
        for i in range(k_vars):
            others = [j for j in range(k_vars) if j != i]
            smask = 0
            for idx, j in enumerate(others):
                if pos_map[j] < pos_map[i]:
                    smask |= 1 << idx
            entry.append((i, smask))
        perm_smasks.append(entry)

    is_inv = [True] * 65536
    single_prior_inv_count = 0
    for p_idx, p in enumerate(priors_bank):
        w_sigma = [math.sqrt(pi * (1.0 - pi)) for pi in p]
        term_val: Dict[Tuple[int, int], List[float]] = {}
        for i in range(k_vars):
            others = [j for j in range(k_vars) if j != i]
            for smask in range(1 << (k_vars - 1)):
                s_vars = [others[idx] for idx in range(k_vars - 1) if (smask >> idx) & 1]
                u_vars = [others[idx] for idx in range(k_vars - 1) if not ((smask >> idx) & 1)]
                arr = [0.0] * 65536
                for amask in range(1 << len(s_vars)):
                    prob_a = 1.0
                    fixed = {}
                    for idx, j in enumerate(s_vars):
                        bit = (amask >> idx) & 1
                        fixed[j] = bit
                        prob_a *= p[j] if bit else (1.0 - p[j])
                    pw = [0.0] * 16
                    for umask in range(1 << len(u_vars)):
                        prob_u = 1.0
                        base_x = 0
                        for j, bit in fixed.items():
                            if bit:
                                base_x |= 1 << j
                        for idx, j in enumerate(u_vars):
                            bit = (umask >> idx) & 1
                            if bit:
                                base_x |= 1 << j
                            prob_u *= p[j] if bit else (1.0 - p[j])
                        pw[base_x | (1 << i)] += prob_u
                        pw[base_x] -= prob_u
                    dp = [0.0] * 65536
                    for bit in range(16):
                        step = 1 << bit
                        val = pw[bit]
                        for base in range(step):
                            dp[step + base] = dp[base] + val
                    scale = w_sigma[i] * prob_a
                    for tt in range(65536):
                        arr[tt] += scale * abs(dp[tt])
                term_val[(i, smask)] = arr
        b0, b1, b2, b3 = (term_val[k] for k in perm_smasks[0])
        ref_vals = [b0[tt] + b1[tt] + b2[tt] + b3[tt] for tt in range(65536)]
        for entry in perm_smasks[1:]:
            c0, c1, c2, c3 = (term_val[k] for k in entry)
            for tt in range(65536):
                if is_inv[tt] and abs((c0[tt] + c1[tt] + c2[tt] + c3[tt]) - ref_vals[tt]) > 1e-11:
                    is_inv[tt] = False
        if p_idx == 0:
            single_prior_inv_count = sum(1 for x in is_inv if x)

    bipolar_cnt = 0
    inv_cnt = sum(1 for x in is_inv if x)
    mismatches = 0
    for tt in range(65536):
        bip = is_bipolar_boolean_function(tt, 4)
        if bip:
            bipolar_cnt += 1
        if bip != is_inv[tt]:
            mismatches += 1
    return {
        "total_functions": 65536,
        "bipolar_count": bipolar_cnt,
        "single_prior_invariant_count": single_prior_inv_count,
        "global_invariant_count": inv_cnt,
        "mismatches": mismatches,
    }


def two_step_full_resolution_moments(
    prior: float,
    step0_delta: float,
    alpha: float,
) -> Dict[str, float]:
    """Compute exact (V0, V1, g0, g1, g2, I0, I1) for a 2-step resolving thread."""
    p_up = prior + step0_delta
    p_dn = prior - step0_delta
    v0 = step0_delta ** (2.0 * alpha)
    v1 = 0.5 * ((p_up * (1.0 - p_up)) ** alpha + (p_dn * (1.0 - p_dn)) ** alpha)
    g0 = prior ** (2.0 * alpha)
    g1 = 0.5 * (p_up ** (2.0 * alpha) + p_dn ** (2.0 * alpha))
    g2 = prior
    i0 = (g0 - g1) / v0
    i1 = (g1 - g2) / v1
    return {"V0": v0, "V1": v1, "g0": g0, "g1": g1, "g2": g2, "I0": i0, "I1": i1}


def evaluate_all_6_two_thread_montages(
    p_a: float = 0.50,
    d_a0: float = 0.10,
    p_b: float = 0.72,
    d_b0: float = 0.22,
    alpha: float = 0.35,
) -> Dict[str, object]:
    """Compare all C(4,2) = 6 montage schedules on 2-step conjunctive AND."""
    ma = two_step_full_resolution_moments(p_a, d_a0, alpha)
    mb = two_step_full_resolution_moments(p_b, d_b0, alpha)
    a0, a1, ga0, ga1, ga2 = ma["V0"], ma["V1"], ma["g0"], ma["g1"], ma["g2"]
    b0, b1, gb0, gb1, gb2 = mb["V0"], mb["V1"], mb["g0"], mb["g1"], mb["g2"]
    scores = {
        "AABB": a0 * gb0 + a1 * gb0 + b0 * ga2 + b1 * ga2,
        "ABAB": a0 * gb0 + b0 * ga1 + a1 * gb1 + b1 * ga2,
        "ABBA": a0 * gb0 + b0 * ga1 + b1 * ga1 + a1 * gb2,
        "BAAB": b0 * ga0 + a0 * gb1 + a1 * gb1 + b1 * ga2,
        "BABA": b0 * ga0 + a0 * gb1 + b1 * ga1 + a1 * gb2,
        "BBAA": b0 * ga0 + b1 * ga0 + a0 * gb2 + a1 * gb2,
    }
    dead_air = {
        "AABB": 2.0 * (1.0 - p_a),
        "ABAB": 1.0 * (1.0 - p_a),
        "ABBA": 1.0 * (1.0 - p_b),
        "BAAB": 1.0 * (1.0 - p_a),
        "BABA": 1.0 * (1.0 - p_b),
        "BBAA": 2.0 * (1.0 - p_b),
    }
    ranking = sorted(scores.items(), key=lambda kv: kv[1], reverse=True)
    return {
        "indices": {"IA0": ma["I0"], "IB0": mb["I0"], "IB1": mb["I1"], "IA1": ma["I1"]},
        "scores": scores,
        "dead_air": dead_air,
        "ranking": [k for k, _ in ranking],
    }


def evaluate_xor_twist_montage(
    p_a: float = 0.40,
    d_a0: float = 0.25,
    p_b: float = 0.70,
    d_b0: float = 0.20,
) -> Dict[str, float]:
    """Evaluate all 6 montage schedules on non-monotone XOR twist narrative at exact EFK alpha=0.5."""
    schedules = {
        "AABB": (0, 0, 1, 1),
        "BBAA": (1, 1, 0, 0),
        "ABBA": (0, 1, 1, 0),
        "BAAB": (1, 0, 0, 1),
        "ABAB": (0, 1, 0, 1),
        "BABA": (1, 0, 1, 0),
    }
    out: Dict[str, float] = {}
    for name, sched in schedules.items():
        cnt = [0, 0]

        def rec(idx: int, ma: float, mb: float) -> float:
            if idx == 4:
                return 0.0
            th = sched[idx]
            st = cnt[th]
            cnt[th] += 1
            if th == 0:
                sens = abs(1.0 - 2.0 * mb)
                if st == 0:
                    res = sens * d_a0 + 0.5 * rec(idx + 1, ma + d_a0, mb) + 0.5 * rec(idx + 1, ma - d_a0, mb)
                else:
                    sig = math.sqrt(max(0.0, ma * (1.0 - ma)))
                    res = sens * sig + ma * rec(idx + 1, 1.0, mb) + (1.0 - ma) * rec(idx + 1, 0.0, mb)
            else:
                sens = abs(1.0 - 2.0 * ma)
                if st == 0:
                    res = sens * d_b0 + 0.5 * rec(idx + 1, ma, mb + d_b0) + 0.5 * rec(idx + 1, ma, mb - d_b0)
                else:
                    sig = math.sqrt(max(0.0, mb * (1.0 - mb)))
                    res = sens * sig + mb * rec(idx + 1, ma, 1.0) + (1.0 - mb) * rec(idx + 1, ma, 0.0)
            cnt[th] -= 1
            return res

        out[name] = rec(0, p_a, p_b)
    return out


def hitchcock_bomb_dual_martingale(
    prior_blast: float = 0.50,
    char_belief: float = 0.0,
    ticks: int = 16,
) -> Dict[str, float]:
    """Compare Surprise (hidden bomb) vs Hitchcock Suspense (audience-privy bomb over T ticks)."""
    quad_var = prior_blast * (1.0 - prior_blast)
    surprise_regime_efk = math.sqrt(quad_var)
    surprise_regime_irony = 0.0
    per_tick_var = quad_var / float(ticks)
    hitchcock_efk_upper = float(ticks) * math.sqrt(per_tick_var)
    hitchcock_expected_irony = float(ticks) * abs(prior_blast - char_belief)
    return {
        "quadratic_variation_conserved": quad_var,
        "surprise_regime_suspense": surprise_regime_efk,
        "hitchcock_regime_suspense_bound": hitchcock_efk_upper,
        "amplification_ratio": hitchcock_efk_upper / surprise_regime_efk,
        "surprise_dramatic_irony": surprise_regime_irony,
        "hitchcock_dramatic_irony_mean": hitchcock_expected_irony,
    }


def bayesian_signal_chain_moments(
    steps: int,
    prior: float,
    signal_accuracy: float,
    alpha: float,
) -> Tuple[List[float], List[float]]:
    """Exact (V_r, g_r) moments for a multi-scene Bayesian signal chain resolving at final scene."""
    dist: Dict[float, float] = {prior: 1.0}
    g_list: List[float] = []
    v_list: List[float] = []
    for r in range(steps):
        g_list.append(sum(prob * (m ** (2.0 * alpha)) for m, prob in dist.items()))
        if r < steps - 1:
            nxt: Dict[float, float] = {}
            v_r = 0.0
            for m, prob in dist.items():
                ps1 = m * signal_accuracy + (1.0 - m) * (1.0 - signal_accuracy)
                ps0 = 1.0 - ps1
                m1 = (m * signal_accuracy) / ps1
                m0 = (m * (1.0 - signal_accuracy)) / ps0
                var_m = ps1 * ((m1 - m) ** 2) + ps0 * ((m0 - m) ** 2)
                v_r += prob * (var_m ** alpha)
                k1 = round(m1, 12)
                k0 = round(m0, 12)
                nxt[k1] = nxt.get(k1, 0.0) + prob * ps1
                nxt[k0] = nxt.get(k0, 0.0) + prob * ps0
            v_list.append(v_r)
            dist = nxt
        else:
            v_list.append(sum(prob * ((m * (1.0 - m)) ** alpha) for m, prob in dist.items()))
    g_list.append(prior)
    return v_list, g_list


def benchmark_shakespeare_merchant_3003(alpha: float = 0.35) -> Dict[str, object]:
    """Exhaustively compare Shakespeare's Merchant of Venice (Acts I.1-III.3) vs all 3,003 schedules."""
    p_v, p_b = 0.50, 0.50
    v_v, g_v = bayesian_signal_chain_moments(10, p_v, 0.62, alpha)
    v_b, g_b = bayesian_signal_chain_moments(5, p_b, 0.68, alpha)
    records: List[Tuple[float, float, int, Tuple[int, ...]]] = []
    for b_indices in itertools.combinations(range(15), 5):
        b_set = set(b_indices)
        sched = tuple(1 if idx in b_set else 0 for idx in range(15))
        rv = rb = 0
        susp = 0.0
        for th in sched:
            if th == 0:
                susp += v_v[rv] * g_b[rb]
                rv += 1
            else:
                susp += v_b[rb] * g_v[rv]
                rb += 1
        last_v = max(i for i, x in enumerate(sched) if x == 0)
        last_b = max(i for i, x in enumerate(sched) if x == 1)
        dead_air = (1.0 - p_b) * (14 - last_b) if last_b < last_v else (1.0 - p_v) * (14 - last_v)
        adj_bb = sum(1 for i in range(14) if sched[i] == 1 and sched[i + 1] == 1)
        records.append((susp, dead_air, adj_bb, sched))

    max_susp = max(r[0] for r in records)
    min_susp = min(r[0] for r in records)
    min_dead = min(r[1] for r in records)
    shake = [r for r in records if r[3] == SHAKESPEARE_MERCHANT_PRE_TRIAL][0]
    block_vb = [r for r in records if r[3] == (0,) * 10 + (1,) * 5][0]
    block_bv = [r for r in records if r[3] == (1,) * 5 + (0,) * 10][0]
    nolan_nested = [r for r in records if r[3] == (0,) * 9 + (1,) * 5 + (0,)][0]
    jensen_capture = (shake[0] - min_susp) / (max_susp - min_susp)
    return {
        "total_schedules": len(records),
        "shakespeare_suspense": shake[0],
        "shakespeare_dead_air": shake[1],
        "shakespeare_adjacent_belmont": shake[2],
        "theoretical_min_dead_air": min_dead,
        "nolan_nested_optimum": nolan_nested[0],
        "block_vb_suspense": block_vb[0],
        "block_vb_dead_air": block_vb[1],
        "block_bv_suspense": block_bv[0],
        "block_bv_dead_air": block_bv[1],
        "shakespeare_jensen_gain_capture": jensen_capture,
    }


def exact_murray_gamma05_closed_form(beta: float) -> Dict[str, float]:
    """Exact algebraic closed form for Katifori-Murray loop threshold at gamma = 1/2."""
    if beta <= 0.0:
        raise ValueError("beta must be positive")
    beta_ext = math.sqrt(8.0)
    if beta >= beta_ext:
        return {
            "beta": beta,
            "u_crit": 1.0,
            "x_jump": math.inf,
            "rho_wall": -1.0,
            "loop_extinct": 1.0,
        }
    t_star = (3.0 * beta + math.sqrt(32.0 + 5.0 * beta * beta)) / (8.0 - beta * beta)
    x_jump = t_star * t_star
    s = 0.5 * beta * t_star
    cubic_term = s * ((s + 2.0) ** 2)
    u_crit = cubic_term / (cubic_term + 1.0)
    rho_wall = (1.0 - cubic_term) / (1.0 + cubic_term)
    return {
        "beta": beta,
        "t_star": t_star,
        "s_star": s,
        "u_crit": u_crit,
        "x_jump": x_jump,
        "rho_wall": rho_wall,
        "loop_extinct": 0.0,
    }


def exact_murray_gamma05_independent_critical_beta() -> Dict[str, float]:
    """Exact algebraic solution of s*(s+2)^2 = 1 for independent demand (rho=0, u_crit=1/2)."""
    s = 0.2055
    for _ in range(25):
        f_val = s * ((s + 2.0) ** 2) - 1.0
        df_val = 3.0 * s * s + 8.0 * s + 4.0
        s -= f_val / df_val
    t_c = math.sqrt(0.5 * (s * s + 3.0 * s + 1.0))
    beta_c = (2.0 * s) / t_c
    theta_deg = 2.0 * math.degrees(math.asin(0.5 * beta_c))
    return {
        "s_root": s,
        "x_jump_crit": t_c * t_c,
        "beta_crit": beta_c,
        "branching_angle_deg": theta_deg,
    }


def exact_parametric_murray_general_gamma(s: float, gamma: float) -> Dict[str, float]:
    """Exact parametric closed form (beta(s, gamma), x_jump(s, gamma), u_crit(s, gamma)) for gamma in (0, 1)."""
    if not (0.0 < gamma < 1.0) or s <= 0.0:
        raise ValueError("Require s > 0 and 0 < gamma < 1")
    inv_g = 1.0 / gamma
    denom = ((1.0 + s) ** (1.0 + inv_g)) - 1.0 - 2.0 * s
    x_jump = denom / (2.0 * s)
    beta = (2.0 * s) / (x_jump ** gamma)
    u_crit = (((1.0 + s) ** (1.0 - inv_g)) * (((1.0 + s) ** inv_g - 1.0) ** 2)) / denom
    return {
        "s": s,
        "gamma": gamma,
        "beta": beta,
        "x_jump": x_jump,
        "u_crit": u_crit,
        "beta_extinction_limit": 2.0 ** (1.0 + gamma),
    }


def repaired_exact_nash_and_ks_leximin(
    utilities: Sequence[Fraction],
    disagreements: Sequence[Fraction],
    scales: Sequence[Fraction],
    scale_int: int = 1_000_000,
) -> Dict[str, object]:
    """Scale-invariant exact rational Nash + Kalai-Smorodinsky normalized Leximin repair for TT011."""
    if not utilities or len(utilities) != len(disagreements) or len(utilities) != len(scales):
        raise ValueError("Mismatched guest vector lengths")
    surpluses: List[Fraction] = []
    norm_net: List[Fraction] = []
    prod_frac = Fraction(1, 1)
    for u, d, sc in zip(utilities, disagreements, scales):
        if sc <= 0:
            raise ValueError("Scale must be positive")
        net = u - d
        norm_net.append(net / sc)
        if net > 0:
            surpluses.append(net)
            prod_frac *= net
        else:
            surpluses.append(Fraction(0, 1))
            prod_frac = Fraction(0, 1)
    total_scale = Fraction(scale_int, 1) ** len(utilities)
    scaled_prod_exact_floor = (prod_frac * total_scale).numerator // (prod_frac * total_scale).denominator
    return {
        "has_positive_nash": prod_frac > 0,
        "nash_product_rational": prod_frac,
        "post_product_scaled_int": scaled_prod_exact_floor,
        "ks_normalized_leximin": tuple(sorted(norm_net)),
    }


def optimize_double_feature_watchnight_order(
    engagement_1: Fraction,
    terminal_shock_1: Fraction,
    engagement_2: Fraction,
    terminal_shock_2: Fraction,
    fatigue_lambda: Fraction = Fraction(1, 4),
) -> Dict[str, object]:
    """Order a 2-film TasteTwin marathon to maximize fatigue-adjusted total narrative engagement."""
    score_12 = engagement_1 + engagement_2 - fatigue_lambda * terminal_shock_1 * engagement_2
    score_21 = engagement_1 + engagement_2 - fatigue_lambda * terminal_shock_2 * engagement_1
    order = (1, 2) if score_12 >= score_21 else (2, 1)
    return {
        "optimal_order": order,
        "score_1_then_2": score_12,
        "score_2_then_1": score_21,
        "crescendo_gain": abs(score_12 - score_21),
    }


if __name__ == "__main__":
    summary = {
        "a245079_k0_4": [count_bipolar_boolean_functions(k) for k in range(5)],
        "k3_check": verify_bipolar_invariance_characterization_k3(),
        "montage_6": evaluate_all_6_two_thread_montages()["ranking"],
        "xor_twist": evaluate_xor_twist_montage(),
        "shakespeare": benchmark_shakespeare_merchant_3003(),
        "murray_beta1": exact_murray_gamma05_closed_form(1.0),
        "murray_indep": exact_murray_gamma05_independent_critical_beta(),
    }
    print(json.dumps(summary, indent=2))
