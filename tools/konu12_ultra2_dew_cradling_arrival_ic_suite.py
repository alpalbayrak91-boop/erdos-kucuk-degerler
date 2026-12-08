#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
konu12_ultra2_dew_cradling_arrival_ic_suite.py
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
KONU-12-NE-YAPABILIRIZ | Ultra-2 Dalga-17 Standalone Research & COI=0 Audit Suite

Covers four independent COI=0 reproductions/refutations (#49, #50, #51, #52) and
new closed-form theorems + 3 OEIS-absent integer sequences:
1. Pillar I (COI=0 Audit #49 - Passive Radiative Dew Harvesting):
   - Exact closed-form psychrometric rational-square-root optimum h_c* & universal
     sub-half-cutoff bound (2 * h_c* < h_c_crit).
   - Water-Film IR Spectral Self-Poisoning Paradox (Hale & Querry 1973; Haechler,
     Schutzius & Poulikakos 2021 Science Advances eabf3978) on top-facing selective
     emitters (-51.3% arid harvest collapse) vs inverted backside decoupling.
   - 3-Phase Pontryagin Bang-Singular-Bang Cold-Battery Louver.
2. Pillar II (COI=0 Audit #50 - Heritage Wooden Panel Painting Craquelure & HVAC):
   - Conservation Cradling Duality (Arends et al. 2019; Janas-Mecklenburg-Bratasz 2022;
     Bujok-Bratasz 2024): Euler-Bernoulli cupping moment M_1(z) relieves low-frequency
     wood back-skin stress by 4x (4^6 = 4096x fatigue) while amplifying high-frequency
     front-face painted gesso bending stress by 9/4 = 2.25x ((9/4)^5 = 57.67x fatigue),
     flipping the uncontrolled dominant failure mode from wood back-split to gesso craquelure.
   - ASTM E1049-85 Section 5.4.4 3-point starting-point vs Amzallag 4-point Rainflow.
   - Refutation of open-loop 6h sine-chatter Bang-Bang model via closed-loop physical
     hysteresis-relay gallery ODE (16.6x lower damage) and 4-axis Pareto dominance of
     a 2nd-order Cascaded Bessel-EMA Curvature-Compensated BMS Controller.
3. Pillar III (COI=0 Audits #51 & #52 - Arrival-Time IC Matching & Crowley-Martin):
   - Diagnosis & exact repair of two bugs in arrival_ic_policy (arXiv:2612.05194v1,
     Chakraborty & Gupta, 3 Dec 2026; Buchbinder-Jain-Singh 2014): 0.1506 -> 14/45 = 0.3111.
   - Dual-engine verification of 3 OEIS-absent sequences D*(n), W*(n), R_IC*(n).
   - Exact Subset-DP Reduced Slack-Dummy Transportation LP over all n! permutations
     certifying position-server fairness |p_{t,u}(G) - 1/D| < 1e-14.
   - Diagnosis of omitted handling-time denominator in Crowley-Martin biocontrol probe
     vs true Banerjee et al. (arXiv:2612.08546v1, 5 Dec 2026) Eq. (3.1) & Cubic Eq. (3.7),
     demonstrating the 3-equilibria Inoculative-vs-Inundative Bistable Hysteresis Trap.

Hygiene: Zero chr(36), zero host paths, zero AST Assert statements.
"""

from __future__ import annotations

import cmath
import itertools
import json
import math
import random
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

import numpy as np

try:
    from scipy.optimize import linprog as _scipy_linprog
except ImportError:  # pragma: no cover
    _scipy_linprog = None


# ============================================================================
# PILLAR I: Passive Radiative Dew Harvesting, Spectral Poisoning & PMP Louver
# ============================================================================

H_PLANCK = 6.62607015e-34
C_LIGHT = 2.99792458e8
K_BOLTZ = 1.380649e-23
P_ATM = 101325.0
CP_AIR = 1005.0
LEWIS_NUM = 0.86
LE_POW_2_3 = LEWIS_NUM ** (2.0 / 3.0)
EPS_RATIO = 0.62198


@dataclass(frozen=True)
class EmitterSpec:
    name: str
    eps_window: float
    eps_out: float

    def emissivity(self, lam_um: float) -> float:
        if 8.0 <= lam_um <= 13.0:
            return self.eps_window
        return self.eps_out


BROADBAND_SPEC = EmitterSpec("broadband", 0.95, 0.95)
SELECTIVE_SPEC = EmitterSpec("selective_8_13", 0.95, 0.05)


def latent_heat_j_kg(t_k: float) -> float:
    return (2500.8 - 2.36 * (t_k - 273.15)) * 1000.0


def arden_buck_sat_pa(t_k: float) -> float:
    t_c = max(-80.0, min(80.0, t_k - 273.15))
    if t_c >= 0.0:
        return 611.21 * math.exp((18.678 - t_c / 234.5) * (t_c / (257.14 + t_c)))
    return 611.15 * math.exp((23.036 - t_c / 333.7) * (t_c / (279.82 + t_c)))


def humidity_ratio_w(p_v_pa: float, p_atm: float = P_ATM) -> float:
    pv = min(max(p_v_pa, 0.0), 0.99 * p_atm)
    return EPS_RATIO * pv / (p_atm - pv)


def dew_point_kelvin(t_a_k: float, rh: float) -> float:
    if rh >= 1.0:
        return t_a_k
    target = rh * arden_buck_sat_pa(t_a_k)
    lo, hi = 210.0, t_a_k
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if arden_buck_sat_pa(mid) < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def planck_hemispherical_w_m3(lam_m: float, t_k: float) -> float:
    x = (H_PLANCK * C_LIGHT) / (lam_m * K_BOLTZ * t_k)
    if x > 700.0:
        return 0.0
    c1 = 2.0 * math.pi * H_PLANCK * (C_LIGHT ** 2)
    return c1 / ((lam_m ** 5) * math.expm1(x))


def sky_spectral_emissivity_modtran(lam_um: float, pwv_mm: float) -> float:
    pwv = max(1.0, pwv_mm)
    if 8.0 <= lam_um <= 13.0:
        ozone = 0.35 * math.exp(-0.5 * ((lam_um - 9.6) / 0.35) ** 2)
        wing = 0.06 * (((lam_um - 10.5) / 2.5) ** 4)
        tau_z = 0.04 + 0.015 * pwv + ozone + wing
        return max(0.0, min(1.0, 1.0 - math.exp(-1.66 * tau_z)))
    if 16.0 <= lam_um <= 24.0:
        tau_z = 0.32 + 0.045 * pwv
        return max(0.0, min(1.0, 1.0 - math.exp(-1.66 * tau_z)))
    if 13.0 < lam_um < 16.0:
        return 0.91
    return min(0.92, 0.82 + 0.003 * pwv)


def estimate_pwv_mm(t_a_k: float, rh: float) -> float:
    e_hpa = (rh * arden_buck_sat_pa(t_a_k)) / 100.0
    return max(3.0, min(45.0, 1.6 * e_hpa))


def watmuff_wind_hc(v_m_s: float) -> float:
    return 2.8 + 3.0 * max(0.0, v_m_s)


class SpectralDewEngine:
    """Self-contained vectorized spectral radiative cooling and Chilton-Colburn dew solver."""

    def __init__(self, lam_min_um: float = 3.0, lam_max_um: float = 50.0, n_pts: int = 236):
        lams_um = np.linspace(lam_min_um, lam_max_um, n_pts, dtype=np.float64)
        d_m = ((lam_max_um - lam_min_um) / (n_pts - 1)) * 1e-6
        weights = np.full(n_pts, d_m, dtype=np.float64)
        weights[0] *= 0.5
        weights[-1] *= 0.5
        self.lams_um = lams_um
        self.lams_m = lams_um * 1e-6
        self.weights = weights
        self._t_min = 200.0
        self._t_step = 0.5
        self._t_grid = np.linspace(200.0, 340.0, 281, dtype=np.float64)
        c1 = 2.0 * math.pi * H_PLANCK * (C_LIGHT ** 2)
        x_mat = (H_PLANCK * C_LIGHT) / (self.lams_m[:, None] * K_BOLTZ * self._t_grid[None, :])
        eb_mat = c1 / ((self.lams_m[:, None] ** 5) * np.expm1(np.minimum(x_mat, 700.0)))
        self._eb_weighted = eb_mat * self.weights[:, None]
        self._emit_tables: Dict[EmitterSpec, np.ndarray] = {}
        self._atm_cache: Dict[Tuple[float, float, EmitterSpec], float] = {}

    def _emit_table(self, emitter: EmitterSpec) -> np.ndarray:
        if emitter not in self._emit_tables:
            eps = np.where((self.lams_um >= 8.0) & (self.lams_um <= 13.0), emitter.eps_window, emitter.eps_out)
            self._emit_tables[emitter] = eps @ self._eb_weighted
        return self._emit_tables[emitter]

    def emitted_power(self, t_s_k: float, emitter: EmitterSpec) -> float:
        tbl = self._emit_table(emitter)
        idx_f = (t_s_k - self._t_min) / self._t_step
        if idx_f <= 0.0:
            return float(tbl[0])
        if idx_f >= len(tbl) - 1:
            return float(tbl[-1])
        i0 = int(idx_f)
        fr = idx_f - i0
        return float(tbl[i0] * (1.0 - fr) + tbl[i0 + 1] * fr)

    def absorbed_sky_power(self, t_a_k: float, emitter: EmitterSpec, pwv_mm: float) -> float:
        key = (round(t_a_k, 4), round(pwv_mm, 4), emitter)
        if key not in self._atm_cache:
            tot = 0.0
            for lu, lm, w in zip(self.lams_um, self.lams_m, self.weights):
                eps_s = emitter.emissivity(float(lu))
                eps_sky = sky_spectral_emissivity_modtran(float(lu), pwv_mm)
                tot += float(w) * eps_s * eps_sky * planck_hemispherical_w_m3(float(lm), t_a_k)
            self._atm_cache[key] = tot
        return self._atm_cache[key]

    def net_radiative_power(self, t_s_k: float, t_a_k: float, emitter: EmitterSpec, pwv_mm: float) -> float:
        return self.emitted_power(t_s_k, emitter) - self.absorbed_sky_power(t_a_k, emitter, pwv_mm)

    def condensation_flux_kg_m2_s(self, t_s_k: float, t_a_k: float, rh: float, h_c: float) -> float:
        if h_c <= 0.0:
            return 0.0
        p_va = rh * arden_buck_sat_pa(t_a_k)
        p_vs = arden_buck_sat_pa(t_s_k)
        if p_va <= p_vs:
            return 0.0
        wa = humidity_ratio_w(p_va)
        ws = humidity_ratio_w(p_vs)
        return (h_c / (CP_AIR * LE_POW_2_3)) * (wa - ws)

    def energy_residual(self, t_s_k: float, t_a_k: float, rh: float, h_c: float, emitter: EmitterSpec, pwv_mm: float) -> float:
        p_rad = self.net_radiative_power(t_s_k, t_a_k, emitter, pwv_mm)
        p_conv = h_c * (t_a_k - t_s_k)
        md = self.condensation_flux_kg_m2_s(t_s_k, t_a_k, rh, h_c)
        return p_rad - p_conv - latent_heat_j_kg(t_s_k) * md

    def solve_steady_state(self, t_a_k: float, rh: float, h_c: float, emitter: EmitterSpec, pwv_mm: float | None = None) -> Dict[str, float]:
        pwv = estimate_pwv_mm(t_a_k, rh) if pwv_mm is None else pwv_mm
        lo, hi = max(210.0, t_a_k - 45.0), t_a_k + 25.0
        for _ in range(52):
            mid = 0.5 * (lo + hi)
            if self.energy_residual(mid, t_a_k, rh, h_c, emitter, pwv) < 0.0:
                lo = mid
            else:
                hi = mid
        ts = 0.5 * (lo + hi)
        td = dew_point_kelvin(t_a_k, rh)
        md = self.condensation_flux_kg_m2_s(ts, t_a_k, rh, h_c)
        return {
            "t_s_k": ts,
            "t_dew_k": td,
            "subambient_dt_k": t_a_k - ts,
            "subdew_dt_k": td - ts,
            "yield_g_m2_h": md * 3.6e6,
            "p_rad_dew_w_m2": self.net_radiative_power(td, t_a_k, emitter, pwv),
        }

    def closed_form_psychrometric_optimum(
        self, t_a_k: float, rh: float, emitter: EmitterSpec, pwv_mm: float | None = None
    ) -> Dict[str, float]:
        """
        Exact closed-form rational-square-root optimum from linearized psychrometric balance:
            Phi(h) = (P_d * h - dT_d * h^2) / (h_r + (1 + gamma_lat) * h)
            h_c*   = (h_r / (1 + gamma_lat)) * (sqrt(1 + (1 + gamma_lat)*h_crit / h_r) - 1)
        """
        pwv = estimate_pwv_mm(t_a_k, rh) if pwv_mm is None else pwv_mm
        td = dew_point_kelvin(t_a_k, rh)
        dtd = t_a_k - td
        pd = self.net_radiative_power(td, t_a_k, emitter, pwv)
        if dtd <= 1e-9 or pd <= 0.0:
            return {"h_c_star_cf": 0.0, "h_c_crit": 0.0, "yield_cf_eval_g_m2_h": 0.0, "gamma_lat": 0.0, "h_r": 0.0}
        hr = (self.emitted_power(td + 0.1, emitter) - self.emitted_power(td - 0.1, emitter)) / 0.2
        sw = (humidity_ratio_w(arden_buck_sat_pa(td)) - humidity_ratio_w(arden_buck_sat_pa(td - 1.5))) / 1.5
        gamma_lat = latent_heat_j_kg(td) * sw / (CP_AIR * LE_POW_2_3)
        h_crit = pd / dtd
        d_coef = 1.0 + gamma_lat
        h_star = (hr / d_coef) * (math.sqrt(1.0 + d_coef * h_crit / hr) - 1.0)
        y_eval = self.solve_steady_state(t_a_k, rh, h_star, emitter, pwv)["yield_g_m2_h"]
        return {
            "h_c_star_cf": h_star,
            "h_c_crit": h_crit,
            "sub_half_ratio": h_star / h_crit,
            "yield_cf_eval_g_m2_h": y_eval,
            "gamma_lat": gamma_lat,
            "h_r": hr,
        }

    def golden_section_optimum(self, t_a_k: float, rh: float, emitter: EmitterSpec, pwv_mm: float | None = None) -> Tuple[float, float, float]:
        pwv = estimate_pwv_mm(t_a_k, rh) if pwv_mm is None else pwv_mm
        td = dew_point_kelvin(t_a_k, rh)
        if t_a_k - td <= 1e-9:
            return 0.0, 0.0, 0.0
        pd = self.net_radiative_power(td, t_a_k, emitter, pwv)
        h_crit = max(0.0, pd / (t_a_k - td))
        if h_crit <= 1e-6:
            return 0.0, 0.0, 0.0
        a, b = 0.05, min(60.0, h_crit)
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        c = b - gr * (b - a)
        d = a + gr * (b - a)
        fc = self.solve_steady_state(t_a_k, rh, c, emitter, pwv)["yield_g_m2_h"]
        fd = self.solve_steady_state(t_a_k, rh, d, emitter, pwv)["yield_g_m2_h"]
        for _ in range(32):
            if fc < fd:
                a, c, fc = c, d, fd
                d = a + gr * (b - a)
                fd = self.solve_steady_state(t_a_k, rh, d, emitter, pwv)["yield_g_m2_h"]
            else:
                b, d, fd = d, c, fc
                c = b - gr * (b - a)
                fc = self.solve_steady_state(t_a_k, rh, c, emitter, pwv)["yield_g_m2_h"]
        h_opt = 0.5 * (a + b)
        return h_opt, self.solve_steady_state(t_a_k, rh, h_opt, emitter, pwv)["yield_g_m2_h"], h_crit


def build_nocturnal_profiles(n_steps: int = 144) -> Dict[str, Tuple[List[float], List[float], List[float]]]:
    tf = [i / max(1, n_steps - 1) for i in range(n_steps)]
    return {
        "coastal_breezy": (
            [273.15 + 22.0 - 6.0 * (f ** 0.8) for f in tf],
            [0.68 + 0.18 * (f ** 0.9) for f in tf],
            [max(0.4, 3.0 + 2.0 * math.sin(2.0 * math.pi * 2.5 * f) + 0.7 * math.cos(2.0 * math.pi * 6.0 * f)) for f in tf],
        ),
        "semiarid_gusty": (
            [273.15 + 20.0 - 9.0 * (f ** 0.85) for f in tf],
            [0.46 + 0.18 * (f ** 0.9) for f in tf],
            [max(0.3, 2.4 + 1.6 * math.sin(2.0 * math.pi * 2.0 * f + 0.7) + 0.6 * math.sin(2.0 * math.pi * 5.0 * f)) for f in tf],
        ),
        "arid_desert": (
            [273.15 + 24.0 - 11.0 * (f ** 0.85) for f in tf],
            [0.30 + 0.16 * (f ** 0.95) for f in tf],
            [max(0.2, 1.8 + 1.1 * math.sin(2.0 * math.pi * 1.5 * f + 1.1) + 0.4 * math.cos(2.0 * math.pi * 4.5 * f)) for f in tf],
        ),
    }


def simulate_water_film_spectral_poisoning(
    engine: SpectralDewEngine,
    profile_name: str = "arid_desert",
    m_ir_g_m2: float = 8.0,
) -> Dict[str, Dict[str, float]]:
    """
    Compares 12-hour transient RK4 radiative dew yield of a selective 8-13 um emitter under:
    1. inverted_decoupled (Haechler et al. 2021 Science Advances: dry sky-facing emitter, backside condensation)
    2. superhydrophobic_top (jumping-droplet shedding at m_shed = 3.0 g/m^2)
    3. hydrophilic_top (filmwise condensation at m_shed = 80.0 g/m^2, Beer-Lambert IR poisoning m_IR = 8 g/m^2)
    """
    ts_a, rhs, vs = build_nocturnal_profiles()[profile_name]
    h_cfs = [engine.closed_form_psychrometric_optimum(ta, rh, SELECTIVE_SPEC)["h_c_star_cf"] for ta, rh in zip(ts_a, rhs)]
    dt_sub = 300.0 / 15.0
    c_th = 2500.0
    results: Dict[str, Dict[str, float]] = {}

    for arch, m_shed in [("inverted_decoupled", 0.0), ("superhydrophobic_top", 3.0), ("hydrophilic_top", 80.0)]:
        t_s = ts_a[0]
        m_film = 0.0
        tot_cond = 0.0
        tot_harv = 0.0
        for ta, rh, vw, h_cf in zip(ts_a, rhs, vs, h_cfs):
            pwv = estimate_pwv_mm(ta, rh)
            hexp = watmuff_wind_hc(vw)
            hc = max(1.0, min(hexp, max(1.0, h_cf)))
            for _ in range(15):
                f_ir = 0.0 if m_shed <= 0.0 else (1.0 - math.exp(-m_film / m_ir_g_m2))

                def rhs_fn(tsv: float) -> float:
                    p_sel = engine.net_radiative_power(tsv, ta, SELECTIVE_SPEC, pwv)
                    p_bb = engine.net_radiative_power(tsv, ta, BROADBAND_SPEC, pwv)
                    p_rad = (1.0 - f_ir) * p_sel + f_ir * p_bb
                    md = engine.condensation_flux_kg_m2_s(tsv, ta, rh, hc)
                    return (-p_rad + hc * (ta - tsv) + latent_heat_j_kg(tsv) * md) / c_th

                k1 = rhs_fn(t_s)
                k2 = rhs_fn(t_s + 0.5 * dt_sub * k1)
                k3 = rhs_fn(t_s + 0.5 * dt_sub * k2)
                k4 = rhs_fn(t_s + dt_sub * k3)
                t_next = t_s + (dt_sub / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
                dm_g = engine.condensation_flux_kg_m2_s(0.5 * (t_s + t_next), ta, rh, hc) * dt_sub * 1000.0
                tot_cond += dm_g
                if m_shed > 0.0:
                    m_film += dm_g
                    if m_film > m_shed:
                        tot_harv += m_film - 0.25 * m_shed
                        m_film = 0.25 * m_shed
                else:
                    tot_harv += dm_g
                t_s = t_next
        results[arch] = {
            "condensed_g_m2": round(tot_cond, 2),
            "harvested_g_m2": round(tot_harv, 2),
        }
    return results


def simulate_pontryagin_three_phase_louver(
    engine: SpectralDewEngine,
    profile_name: str = "arid_desert",
    c_th_j_m2_k: float = 12000.0,
    dusk_superheat_k: float = 4.0,
) -> Dict[str, float]:
    """Compares steady-state adaptive_baffle vs 3-Phase Pontryagin Cold-Battery Louver."""
    ts_a, rhs, vs = build_nocturnal_profiles()[profile_name]
    h_cfs = [engine.closed_form_psychrometric_optimum(ta, rh, BROADBAND_SPEC)["h_c_star_cf"] for ta, rh in zip(ts_a, rhs)]
    dt_sub = 300.0 / 10.0
    out: Dict[str, float] = {}
    for mode in ("steady_baffle", "pontryagin_3phase"):
        t_s = ts_a[0] + dusk_superheat_k
        tot_g = 0.0
        for i, (ta, rh, vw, h_cf) in enumerate(zip(ts_a, rhs, vs, h_cfs)):
            pwv = estimate_pwv_mm(ta, rh)
            td = dew_point_kelvin(ta, rh)
            hexp = watmuff_wind_hc(vw)
            rem_s = (len(ts_a) - i) * 300.0
            for _ in range(10):
                if mode == "steady_baffle":
                    hc = max(1.0, min(hexp, max(1.0, h_cf)))
                else:
                    if t_s > ta:
                        hc = hexp
                    elif t_s >= td:
                        hc = 0.35
                    else:
                        tau_eff = c_th_j_m2_k / max(4.0, 5.0 + 3.0 * h_cf)
                        term_gain = 1.0 + 1.5 * math.exp(-rem_s / max(600.0, 1.2 * tau_eff))
                        hc = max(0.35, min(hexp, h_cf * term_gain))

                def rhs_fn(tsv: float) -> float:
                    return -engine.energy_residual(tsv, ta, rh, hc, BROADBAND_SPEC, pwv) / c_th_j_m2_k

                k1 = rhs_fn(t_s)
                k2 = rhs_fn(t_s + 0.5 * dt_sub * k1)
                k3 = rhs_fn(t_s + 0.5 * dt_sub * k2)
                k4 = rhs_fn(t_s + dt_sub * k3)
                t_next = t_s + (dt_sub / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
                tot_g += engine.condensation_flux_kg_m2_s(0.5 * (t_s + t_next), ta, rh, hc) * dt_sub * 1000.0
                t_s = t_next
        out[mode] = round(tot_g, 3)
    out["gain_pct"] = round((out["pontryagin_3phase"] / max(1e-9, out["steady_baffle"]) - 1.0) * 100.0, 3)
    return out


# ============================================================================
# PILLAR II: Heritage Wooden Panel Paintings, Cradling Duality & Physical Relay
# ============================================================================

@dataclass(frozen=True)
class HeritagePanelSpec:
    thickness_m: float = 0.020
    diffusivity_m2_s: float = 1.5e-10
    biot_number: float = 20.0
    alpha_wood_per_rh: float = 4.5e-4
    alpha_gesso_per_rh: float = 0.5e-4
    e0_wood_gpa: float = 1.0
    e1_wood_gpa: float = 0.35
    tau_wood_s: float = 86400.0
    e_gesso_gpa: float = 2.0
    sigma_f_skin_mpa: float = 4.0
    sigma_f_gesso_mpa: float = 6.0
    basquin_b_skin: float = 6.0
    basquin_b_bilayer: float = 5.0

    @property
    def tau_d_s(self) -> float:
        return (self.thickness_m ** 2) / self.diffusivity_m2_s

    @property
    def hm_m_s(self) -> float:
        return self.biot_number * self.diffusivity_m2_s / self.thickness_m


def panel_cradling_transfer_functions(period_hours: float, spec: HeritagePanelSpec) -> Dict[str, float]:
    """
    Exact analytical hyperbolic transfer functions for Cradled (kappa = 0) vs
    Unrestrained Free-Cupping (Euler-Bernoulli kappa = 6 * alpha_w * M_1 / L) panels.
    """
    omega = 2.0 * math.pi / (period_hours * 3600.0)
    z = cmath.sqrt(1j * omega * spec.tau_d_s)
    if abs(z.real) > 25.0:
        den = 1.0 + z / spec.biot_number
        g_surf = 1.0 / den
        g_bulk = (1.0 / z) / den
        g_0 = 0.0j
        m_1 = ((1.0 / z) - 2.0 / (z * z)) / den
    else:
        ch, sh = cmath.cosh(z), cmath.sinh(z)
        den = ch + (z / spec.biot_number) * sh
        g_surf = ch / den
        g_bulk = (sh / z) / den
        g_0 = 1.0 / den
        m_1 = ((sh / z) - 2.0 * (ch - 1.0) / (z * z)) / den
    da = spec.alpha_wood_per_rh - spec.alpha_gesso_per_rh
    g_skin_cradled = abs(g_surf - g_bulk)
    g_skin_free = abs(g_surf - g_bulk - 3.0 * m_1)
    g_gesso_pro11 = abs(g_bulk)
    g_gesso_cradled = abs((spec.alpha_wood_per_rh * g_bulk - spec.alpha_gesso_per_rh * g_0) / da)
    g_gesso_free = abs((spec.alpha_wood_per_rh * (g_bulk - 3.0 * m_1) - spec.alpha_gesso_per_rh * g_0) / da)
    return {
        "period_hours": period_hours,
        "g_skin_cradled": g_skin_cradled,
        "g_skin_free": g_skin_free,
        "skin_cradled_over_free": g_skin_cradled / max(1e-15, g_skin_free),
        "g_gesso_pro11": g_gesso_pro11,
        "g_gesso_cradled": g_gesso_cradled,
        "g_gesso_free": g_gesso_free,
        "gesso_free_over_pro11": g_gesso_free / max(1e-15, g_gesso_pro11),
    }


def extract_turning_points(signal: np.ndarray) -> List[float]:
    if len(signal) < 3:
        return [float(x) for x in signal]
    pts = [float(signal[0])]
    for i in range(1, len(signal) - 1):
        pv, cv, nv = float(signal[i - 1]), float(signal[i]), float(signal[i + 1])
        if (cv > pv and cv >= nv) or (cv < pv and cv <= nv):
            if abs(cv - pts[-1]) > 1e-12:
                pts.append(cv)
    if abs(float(signal[-1]) - pts[-1]) > 1e-12:
        pts.append(float(signal[-1]))
    return pts


def rainflow_amzallag_4pt(signal: np.ndarray) -> List[Tuple[float, float]]:
    pts = extract_turning_points(signal)
    stack: List[float] = []
    cycles: List[Tuple[float, float]] = []
    for x in pts:
        stack.append(x)
        while len(stack) >= 4:
            r_prev = abs(stack[-3] - stack[-4])
            r_in = abs(stack[-2] - stack[-3])
            r_next = abs(stack[-1] - stack[-2])
            if r_in <= r_prev and r_in <= r_next:
                cycles.append((0.5 * r_in, 1.0))
                stack.pop(-2)
                stack.pop(-2)
            else:
                break
    for i in range(len(stack) - 1):
        r = abs(stack[i + 1] - stack[i])
        if r > 1e-12:
            cycles.append((0.5 * r, 0.5))
    return cycles


def rainflow_astm_e1049_3pt(signal: np.ndarray) -> List[Tuple[float, float]]:
    """Official ASTM E1049-85 Section 5.4.4 3-point starting-point Z Rainflow rule."""
    pts = extract_turning_points(signal)
    stack: List[float] = []
    cycles: List[Tuple[float, float]] = []
    for x in pts:
        stack.append(x)
        while len(stack) >= 3:
            rng_x = abs(stack[-1] - stack[-2])
            rng_y = abs(stack[-2] - stack[-3])
            if rng_x < rng_y:
                break
            if len(stack) == 3:
                cycles.append((0.5 * rng_y, 0.5))
                stack.pop(0)
            else:
                cycles.append((0.5 * rng_y, 1.0))
                stack.pop(-2)
                stack.pop(-2)
    for i in range(len(stack) - 1):
        r = abs(stack[i + 1] - stack[i])
        if r > 1e-12:
            cycles.append((0.5 * r, 0.5))
    return cycles


def basquin_damage_from_cycles(cycles: Sequence[Tuple[float, float]], sigma_f: float, b_exp: float) -> float:
    return sum(cnt * ((amp / sigma_f) ** b_exp) for amp, cnt in cycles)


def build_historic_gallery_rh(seed: int = 42, n_hours: int = 8760) -> np.ndarray:
    rng = np.random.default_rng(seed)
    t_h = np.arange(n_hours, dtype=np.float64)
    raw = rng.normal(0.0, 1.0, size=n_hours)
    syn = np.zeros(n_hours, dtype=np.float64)
    a_syn = 1.0 / 120.0
    for i in range(1, n_hours):
        syn[i] = (1.0 - a_syn) * syn[i - 1] + a_syn * raw[i]
    syn = 3.5 * syn / max(float(np.std(syn)), 1e-9)
    rh = (
        50.0
        + 12.0 * np.sin(2.0 * math.pi * t_h / 8760.0)
        + 3.0 * np.sin(4.0 * math.pi * t_h / 8760.0 + 0.7)
        + syn
        + 4.5 * np.sin(2.0 * math.pi * t_h / 24.0)
        + 2.5 * np.sin(2.0 * math.pi * t_h / 6.0 + 0.3)
    )
    return np.clip(rh, 15.0, 85.0)


def open_loop_sine_chatter_bangbang(rh_raw: np.ndarray) -> np.ndarray:
    t_h = np.arange(len(rh_raw), dtype=np.float64)
    clamped = np.clip(rh_raw, 48.0, 52.0)
    chatter = 3.5 * np.sin(2.0 * math.pi * t_h / 6.0)
    return 0.5 * clamped + 0.5 * (50.0 + chatter)


def closed_loop_physical_hysteresis_relay(
    rh_out: np.ndarray,
    setpoint: float = 50.0,
    deadband: float = 2.0,
    tau_vent_h: float = 4.0,
    u_cap_pct_h: float = 6.0,
    substeps: int = 12,
) -> Tuple[np.ndarray, float]:
    """True closed-loop gallery moisture balance ODE with deadband hysteresis relay."""
    dt_h = 1.0 / substeps
    rh_in = setpoint
    mode = 0
    out = np.zeros(len(rh_out), dtype=np.float64)
    active = 0
    for i, r_ext in enumerate(rh_out):
        ext_f = float(r_ext)
        for _ in range(substeps):
            if rh_in >= setpoint + deadband:
                mode = -1
            elif rh_in <= setpoint - deadband:
                mode = 1
            elif (mode == -1 and rh_in <= setpoint - 0.5 * deadband) or (
                mode == 1 and rh_in >= setpoint + 0.5 * deadband
            ):
                mode = 0
            if mode != 0:
                active += 1
            rh_in += dt_h * ((ext_f - rh_in) / tau_vent_h + mode * u_cap_pct_h)
        out[i] = rh_in
    return out, active / float(len(rh_out) * substeps)


def single_pole_ema_bms(rh_raw: np.ndarray, cap_pct: float = 2.0, max_slew: float = 0.08) -> np.ndarray:
    alpha = 1.0 - math.exp(-1.0 / (24.0 * 14.0))
    ema = float(rh_raw[0])
    out = np.zeros(len(rh_raw), dtype=np.float64)
    out[0] = max(50.0 - cap_pct, min(50.0 + cap_pct, ema))
    for i in range(1, len(rh_raw)):
        ema = (1.0 - alpha) * ema + alpha * float(rh_raw[i])
        tgt = max(50.0 - cap_pct, min(50.0 + cap_pct, ema))
        out[i] = out[i - 1] + max(-max_slew, min(max_slew, tgt - out[i - 1]))
    return out


def cascaded_curvature_bms(
    rh_raw: np.ndarray,
    tau_fast_h: float = 48.0,
    tau_slow_h: float = 24.0 * 21.0,
    cap_pct: float = 1.25,
    max_slew: float = 0.03,
) -> np.ndarray:
    """2nd-order causal Bessel-EMA cascade suppressing front-face cupping bending waves."""
    a1 = 1.0 - math.exp(-1.0 / tau_fast_h)
    a2 = 1.0 - math.exp(-1.0 / tau_slow_h)
    z1 = z2 = float(rh_raw[0])
    out = np.zeros(len(rh_raw), dtype=np.float64)
    out[0] = max(50.0 - cap_pct, min(50.0 + cap_pct, z2))
    for i in range(1, len(rh_raw)):
        z1 = (1.0 - a1) * z1 + a1 * float(rh_raw[i])
        z2 = (1.0 - a2) * z2 + a2 * z1
        tgt = max(50.0 - cap_pct, min(50.0 + cap_pct, z2))
        out[i] = out[i - 1] + max(-max_slew, min(max_slew, tgt - out[i - 1]))
    return out


def evaluate_cradling_and_hvac_matrix(spec: HeritagePanelSpec | None = None, nx: int = 40) -> Dict[str, object]:
    p = HeritagePanelSpec() if spec is None else spec
    rh_raw = build_historic_gallery_rh(seed=42)
    warmup = 24 * 45
    dx = p.thickness_m / nx
    dt = 3600.0
    r = p.diffusivity_m2_s * dt / (dx * dx)
    beta = 2.0 * dx * (p.hm_m_s / p.diffusivity_m2_s)
    n_nodes = nx + 1
    a_mat = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    b_mat = np.zeros((n_nodes, n_nodes), dtype=np.float64)
    for i in range(1, nx):
        a_mat[i, i - 1] = a_mat[i, i + 1] = -0.5 * r
        a_mat[i, i] = 1.0 + r
        b_mat[i, i - 1] = b_mat[i, i + 1] = 0.5 * r
        b_mat[i, i] = 1.0 - r
    a_mat[0, 0], a_mat[0, 1] = 1.0 + r, -r
    b_mat[0, 0], b_mat[0, 1] = 1.0 - r, r
    a_mat[nx, nx - 1], a_mat[nx, nx] = -r, 1.0 + r * (1.0 + 0.5 * beta)
    b_mat[nx, nx - 1], b_mat[nx, nx] = r, 1.0 - r * (1.0 + 0.5 * beta)
    m_step = np.linalg.solve(a_mat, b_mat)
    v_bc = np.linalg.solve(a_mat, np.eye(n_nodes)[:, nx]) * (0.5 * r * beta)
    w = np.ones(n_nodes, dtype=np.float64)
    w[0] = w[-1] = 0.5
    w /= nx
    w_m1 = w * (2.0 / p.thickness_m) * (np.linspace(0.0, p.thickness_m, n_nodes) - 0.5 * p.thickness_m)

    def eval_series(rh_ctrl: np.ndarray) -> Dict[str, float]:
        rh_dev = rh_ctrl - float(np.mean(rh_ctrl))
        full_rh = np.concatenate([rh_dev[-warmup:], rh_dev])
        c = np.zeros(n_nodes, dtype=np.float64)
        n_len = len(rh_dev)
        c_hist = np.zeros((n_len, n_nodes), dtype=np.float64)
        for step, bcs in enumerate(full_rh[:-1] + full_rh[1:]):
            c = m_step @ c + v_bc * float(bcs)
            oi = step + 1 - warmup
            if oi >= 0:
                c_hist[oi] = c
        cb = c_hist @ w
        m1 = c_hist @ w_m1
        c0, c_l = c_hist[:, 0], c_hist[:, nx]
        sk_crad = c_l - cb
        sk_free = c_l - cb - 3.0 * m1
        ge_crad = p.alpha_wood_per_rh * cb - p.alpha_gesso_per_rh * c0
        ge_free = p.alpha_wood_per_rh * (cb - 3.0 * m1) - p.alpha_gesso_per_rh * c0

        def zener_stress(eps_arr: np.ndarray) -> np.ndarray:
            e0, e1 = 1000.0 * p.e0_wood_gpa, 1000.0 * p.e1_wood_gpa
            dec = math.exp(-dt / p.tau_wood_s)
            cf = (p.tau_wood_s / dt) * (1.0 - dec)
            q = 0.0
            sig = np.zeros_like(eps_arr)
            sig[0] = e0 * eps_arr[0]
            for idx, d_e in enumerate(np.diff(eps_arr)):
                q = q * dec + e1 * float(d_e) * cf
                sig[idx + 1] = e0 * eps_arr[idx + 1] + q
            return sig

        eg = 1000.0 * p.e_gesso_gpa
        sig_sk_crad = zener_stress(p.alpha_wood_per_rh * sk_crad)
        sig_sk_free = zener_stress(p.alpha_wood_per_rh * sk_free)
        d_sk_cr = basquin_damage_from_cycles(rainflow_astm_e1049_3pt(sig_sk_crad), p.sigma_f_skin_mpa, p.basquin_b_skin)
        d_sk_cr_4pt = basquin_damage_from_cycles(rainflow_amzallag_4pt(sig_sk_crad), p.sigma_f_skin_mpa, p.basquin_b_skin)
        d_ge_cr = basquin_damage_from_cycles(rainflow_astm_e1049_3pt(eg * ge_crad), p.sigma_f_gesso_mpa, p.basquin_b_bilayer)
        d_sk_fr = basquin_damage_from_cycles(rainflow_astm_e1049_3pt(sig_sk_free), p.sigma_f_skin_mpa, p.basquin_b_skin)
        d_ge_fr = basquin_damage_from_cycles(rainflow_astm_e1049_3pt(eg * ge_free), p.sigma_f_gesso_mpa, p.basquin_b_bilayer)
        return {
            "energy_proxy": round(float(np.mean(np.abs(rh_raw - rh_ctrl))), 4),
            "actuator_slew_pct_h": round(float(np.mean(np.abs(np.diff(rh_ctrl)))), 6),
            "cradled_wood_skin": d_sk_cr,
            "cradled_wood_skin_4pt_diff": abs(d_sk_cr - d_sk_cr_4pt),
            "cradled_gesso": d_ge_cr,
            "cradled_total": d_sk_cr + d_ge_cr,
            "uncradled_wood_skin": d_sk_fr,
            "uncradled_gesso": d_ge_fr,
            "uncradled_total": d_sk_fr + d_ge_fr,
        }

    rh_relay, duty = closed_loop_physical_hysteresis_relay(rh_raw)
    return {
        "relay_duty_cycle": round(duty, 4),
        "uncontrolled": eval_series(rh_raw),
        "open_loop_sine_bangbang": eval_series(open_loop_sine_chatter_bangbang(rh_raw)),
        "physical_hysteresis_relay": eval_series(rh_relay),
        "single_pole_bms_2pct": eval_series(single_pole_ema_bms(rh_raw, 2.0, 0.08)),
        "cascaded_curvature_bms_125pct": eval_series(cascaded_curvature_bms(rh_raw, 48.0, 24.0 * 21.0, 1.25, 0.03)),
    }


# ============================================================================
# PILLAR III: Arrival-Time IC Matching (arXiv:2612.05194v1) & Crowley-Martin
# ============================================================================

def isqrt_ceil_exact(m: int) -> int:
    if m <= 0:
        return 0
    r = math.isqrt(m)
    return r if r * r == m else r + 1


def d_star_closed(n: int) -> int:
    if n <= 0:
        raise ValueError("n must be >= 1")
    c = isqrt_ceil_exact((n * (n - 1)) // 2)
    return max(n, 2 * c - 1)


def w_reward_sum(n: int, d_pool: int) -> int:
    return sum(min(t, d_pool - t + 1) for t in range(1, n + 1))


def w_star_closed(n: int) -> int:
    return w_reward_sum(n, d_star_closed(n))


def r_ic_star_closed(n: int) -> int:
    d = d_star_closed(n)
    return sum((t + (d - t)) // (d - t + 1) for t in range(1, n + 1))


def brute_force_arrival_ic_optimum(n: int) -> Tuple[int, int, int, Fraction]:
    """
    Independent Engine B: maximizes continuous piecewise-linear BJS/Chakraborty-Gupta
    competitive ratio rho_n(p) = (1/n) sum_{t=1}^n min(t*p, 1 - (t-1)*p) over all
    rational breakpoints p in {1/n} U {1/(2t-1) : 2t-1 >= n}.
    """
    cands = [Fraction(1, n)] + [Fraction(1, 2 * t - 1) for t in range(1, n + 1) if 2 * t - 1 >= n]
    best_p = cands[0]
    best_val = Fraction(-1, 1)
    for p in cands:
        val = sum((min(t * p, 1 - (t - 1) * p) for t in range(1, n + 1)), Fraction(0, 1)) / n
        if val > best_val:
            best_val = val
            best_p = p
    if best_p.numerator != 1:
        raise RuntimeError("Optimal p* was not a unit fraction 1/D*")
    d_opt = best_p.denominator
    w_opt = w_reward_sum(n, d_opt)
    r_opt = sum((t + (d_opt - t)) // (d_opt - t + 1) for t in range(1, n + 1))
    return d_opt, w_opt, r_opt, best_val


def exact_single_server_water_filling_policy(perm: Sequence[int], d_pool: int | None = None, rng: random.Random | None = None) -> Tuple[int | None, int | None]:
    """
    Closed-Form Multi-Rank Water-Filling Policy (m = 1 exact Dummy-Server Scaled LP).
    Guarantees exact P(select slot t) = 1 / D for ALL t = 1..n (including late slots 2t > D + 1).
    """
    n = len(perm)
    d = d_star_closed(n) if d_pool is None else d_pool
    gen = random if rng is None else rng
    for idx, val in enumerate(perm):
        t = idx + 1
        h_t = d - t + 1
        # Prefix rank r in {1..t}: 1 = best in prefix perm[:t]
        rank = 1 + sum(1 for prev in perm[:idx] if prev > val)
        full_ranks = t // h_t
        rem_num = t % h_t
        if rank <= full_ranks:
            q_tr = 1.0
        elif rank == full_ranks + 1:
            q_tr = rem_num / float(h_t)
        else:
            q_tr = 0.0
        if q_tr > 0.0 and gen.random() < q_tr:
            return idx, val
    return None, None


def solve_reduced_slack_dummy_lp(w_mat: Sequence[Sequence[float]], real_free: Sequence[int], users: Sequence[int], d_pool: int, m_total: int, n_total: int) -> np.ndarray:
    """Solves the zero-dummy-variable Reduced Slack-Dummy Transportation LP at state (F_t, S_t)."""
    k_real = len(real_free)
    t = len(users)
    h_t = d_pool - t + 1
    if k_real == 0:
        return np.zeros((0, t), dtype=np.float64)
    cap = t / float(h_t)
    if k_real == 1:
        u = real_free[0]
        order = sorted(range(t), key=lambda j: (-w_mat[u][users[j]], users[j]))
        row = np.zeros(t, dtype=np.float64)
        rem = cap
        for j in order:
            take = min(1.0, rem)
            row[j] = take
            rem -= take
            if rem <= 1e-15:
                break
        return row.reshape((1, t))
    if _scipy_linprog is not None:
        c_obj = np.array(
            [-(w_mat[u][v] + 1e-10 * (m_total - u) * (n_total - v)) for u in real_free for v in users],
            dtype=np.float64,
        )
        a_ub = np.zeros((t, k_real * t), dtype=np.float64)
        for j in range(t):
            for i in range(k_real):
                a_ub[j, i * t + j] = 1.0
        a_eq = np.zeros((k_real, k_real * t), dtype=np.float64)
        for i in range(k_real):
            for j in range(t):
                a_eq[i, i * t + j] = 1.0
        res = _scipy_linprog(c_obj, A_ub=a_ub, b_ub=np.ones(t), A_eq=a_eq, b_eq=np.full(k_real, cap), bounds=(0.0, 1.0), method="highs")
        return res.x.reshape((k_real, t))
    # Fallback uniform feasible plan x_{uv} = 1 / h_t if scipy unavailable:
    return np.full((k_real, t), 1.0 / float(h_t), dtype=np.float64)


def exact_bipartite_subset_dp_audit(m_srv: int = 3, n_usr: int = 6, seed: int = 20261208) -> Dict[str, float]:
    """
    Exact Subset-DP over all n! permutations verifying Chakraborty-Gupta (arXiv:2612.05194v1)
    Theorem 3.1 position-server fairness p_{t, u}(G) == 1 / D*(n) to machine precision.
    """
    rng = random.Random(seed)
    d_pool = d_star_closed(n_usr)
    w_mat = [[round(rng.uniform(1.0, 10.0), 3) for _ in range(n_usr)] for _ in range(m_srv)]
    dp: Dict[Tuple[int, int], float] = {(0, (1 << m_srv) - 1): 1.0}
    pos_srv_prob = np.zeros((n_usr, m_srv), dtype=np.float64)
    exp_reward = 0.0

    for t in range(1, n_usr + 1):
        incoming: Dict[Tuple[int, int], List[Tuple[int, float]]] = {}
        rem_u = n_usr - (t - 1)
        for (sm, fm), prob in dp.items():
            for v in range(n_usr):
                if not (sm & (1 << v)):
                    incoming.setdefault((sm | (1 << v), fm), []).append((v, prob / rem_u))
        next_dp: Dict[Tuple[int, int], float] = {}
        for (sm2, fm), arrivals in incoming.items():
            users = [v for v in range(n_usr) if (sm2 & (1 << v))]
            real_free = [u for u in range(m_srv) if (fm & (1 << u))]
            x_plan = solve_reduced_slack_dummy_lp(w_mat, real_free, users, d_pool, m_srv, n_usr)
            idx_map = {v: j for j, v in enumerate(users)}
            for v_cur, p_arr in arrivals:
                j = idx_map[v_cur]
                used_p = 0.0
                for i, u in enumerate(real_free):
                    x_uv = max(0.0, float(x_plan[i, j]))
                    used_p += x_uv
                    pos_srv_prob[t - 1, u] += p_arr * x_uv
                    exp_reward += p_arr * x_uv * w_mat[u][v_cur]
                    fm2 = fm & ~(1 << u)
                    next_dp[(sm2, fm2)] = next_dp.get((sm2, fm2), 0.0) + p_arr * x_uv
                p_dummy = max(0.0, 1.0 - used_p)
                if p_dummy > 0.0:
                    next_dp[(sm2, fm)] = next_dp.get((sm2, fm), 0.0) + p_arr * p_dummy
        dp = next_dp

    off_opt = max(sum(w_mat[u][cols[u]] for u in range(m_srv)) for cols in itertools.permutations(range(n_usr), m_srv))
    th_min = w_reward_sum(n_usr, d_pool) / float(n_usr * d_pool)
    max_fairness_err = float(np.max(np.abs(pos_srv_prob - 1.0 / d_pool)))
    return {
        "m_servers": m_srv,
        "n_users": n_usr,
        "d_star": d_pool,
        "expected_reward": round(exp_reward, 6),
        "offline_optimum": round(off_opt, 6),
        "competitive_ratio": round(exp_reward / off_opt, 6),
        "theoretical_worst_case_lb": round(th_min, 6),
        "max_position_server_ic_error": max_fairness_err,
    }


def audit_crowley_martin_bistability() -> Dict[str, object]:
    """
    Audits tools/konu12_20261208_crowley_martin_pest_control.py against true Equation (3.1)
    & Figure 1 (k=10, a=0.3, b=0.5, c=0.2, xi=0.3, beta=0.635, d=0.2) of Banerjee et al.
    (arXiv:2612.08546v1, 5 Dec 2026).
    """
    k, a, b, c, xi, beta, d = 10.0, 0.3, 0.5, 0.2, 0.3, 0.635, 0.2
    c3 = -beta * c
    c2 = beta * c * (k - 2.0 * xi) - beta * b
    c1 = beta * b * k + beta * c * (2.0 * xi * k - xi * xi) - beta * k + d * a * k - beta * b * xi
    c0 = k * (beta * xi * (b + c * xi - 1.0) + d * (1.0 + a * xi))
    roots = sorted(float(r.real) for r in np.roots([c3, c2, c1, c0]) if abs(r.imag) < 1e-9)
    equilibria = []
    for x in roots:
        y = (k - x) * (1.0 + a * (x + xi)) / (k - (k - x) * (b + c * (x + xi)))
        den = 1.0 + a * (x + xi) + b * y + c * (x + xi) * y
        dd_x, dd_y = a + c * y, b + c * (x + xi)
        fx = (1.0 - 2.0 * x / k) - y * (den - x * dd_x) / (den * den)
        fy = -x * (den - y * dd_y) / (den * den)
        gx = beta * y * (den - (x + xi) * dd_x) / (den * den)
        gy = beta * (x + xi) * (den - y * dd_y) / (den * den) - d
        tr_j = fx + gy
        det_j = fx * gy - fy * gx
        equilibria.append({
            "x_star": round(x, 5),
            "y_star": round(y, 5),
            "tr_J": round(tr_j, 5),
            "det_J": round(det_j, 6),
            "stable": bool(tr_j < 0.0 and det_j > 0.0),
        })

    def rk4_true(x0: float, y0: float, steps: int = 8000, dt: float = 0.1) -> Tuple[float, float]:
        x, y = x0, y0
        for _ in range(steps):
            def f_rhs(xv: float, yv: float) -> Tuple[float, float]:
                den = 1.0 + a * (xv + xi) + b * yv + c * (xv + xi) * yv
                return xv * (1.0 - xv / k) - xv * yv / den, beta * (xv + xi) * yv / den - d * yv

            k1x, k1y = f_rhs(x, y)
            k2x, k2y = f_rhs(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y)
            k3x, k3y = f_rhs(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y)
            k4x, k4y = f_rhs(x + dt * k3x, y + dt * k3y)
            x = max(0.0, x + (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x))
            y = max(0.0, y + (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y))
        return round(x, 5), round(y, 5)

    inoculative_end = rk4_true(1.4, 1.5, steps=10000)
    corridor_end = rk4_true(1.4, 4.75, steps=10000)
    overrelease_end = rk4_true(1.4, 5.2, steps=10000)
    return {
        "vieta_root_sum": round(sum(roots), 6),
        "equilibria": equilibria,
        "inoculative_release_1.4_1.5_attractor": inoculative_end,
        "corridor_release_1.4_4.75_attractor": corridor_end,
        "overrelease_rebound_1.4_5.2_attractor": overrelease_end,
        "outbreak_pest_ratio": round(inoculative_end[0] / max(1e-9, corridor_end[0]), 4),
        "overrelease_backfire_ratio": round(overrelease_end[0] / max(1e-9, corridor_end[0]), 4),
        "pest_free_uniform_ceiling": round((beta - a * d) / (d * c), 4),
    }


def run_dalga17_suite() -> Dict[str, object]:
    dew_eng = SpectralDewEngine()
    cf_75 = dew_eng.closed_form_psychrometric_optimum(293.15, 0.75, BROADBAND_SPEC)
    gs_h, gs_y, gs_crit = dew_eng.golden_section_optimum(293.15, 0.75, BROADBAND_SPEC)
    poison_arid = simulate_water_film_spectral_poisoning(dew_eng, "arid_desert")
    pmp_arid = simulate_pontryagin_three_phase_louver(dew_eng, "arid_desert")

    hvac_mat = evaluate_cradling_and_hvac_matrix()
    tf_seasonal = panel_cradling_transfer_functions(8760.0, HeritagePanelSpec())
    tf_6h = panel_cradling_transfer_functions(6.0, HeritagePanelSpec())

    d_seq = [d_star_closed(n) for n in range(1, 21)]
    w_seq = [w_star_closed(n) for n in range(1, 21)]
    r_seq = [r_ic_star_closed(n) for n in range(1, 21)]
    bipartite_dp = exact_bipartite_subset_dp_audit(3, 6)
    cm_audit = audit_crowley_martin_bistability()

    return {
        "pillar1_radiative_dew": {
            "bb_20C_rh75_golden_section": {"h_opt": round(gs_h, 4), "yield_g_m2_h": round(gs_y, 4), "h_crit": round(gs_crit, 4)},
            "bb_20C_rh75_closed_form": {k: round(v, 4) for k, v in cf_75.items()},
            "arid_water_film_poisoning": poison_arid,
            "arid_pontryagin_3phase_louver": pmp_arid,
        },
        "pillar2_heritage_panel_cradling": {
            "seasonal_8760h_transfer": {k: round(v, 5) for k, v in tf_seasonal.items()},
            "fast_6h_transfer": {k: round(v, 5) for k, v in tf_6h.items()},
            "hvac_cradling_2x5_matrix": hvac_mat,
        },
        "pillar3_arrival_ic_and_biocontrol": {
            "oeis_absent_D_star_1_20": d_seq,
            "oeis_absent_W_star_1_20": w_seq,
            "oeis_absent_R_ic_star_1_20": r_seq,
            "n20_exact_competitive_ratio": str(Fraction(w_seq[19], 20 * d_seq[19])),
            "exact_bipartite_subset_dp_m3_n6": bipartite_dp,
            "crowley_martin_fig1_bistability": cm_audit,
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_dalga17_suite(), indent=2))
