#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
Generates ONE unified self-contained Google Colab FREE-TIER compatible nbformat 4.5 notebook
running BOTH Shannon C_7^5 (>= 368 target) and Ramsey R(3, 10; 40) (I_10 = 0 target) IN PARALLEL
for STRAT-357D6C218C (v47_mulayimabi98, mulayimabi98@gmail.com / Carbon):
  - notebooks/colab_parallel_shannon_c7_5_ramsey_r3_10_v47_mulayimabi98_strat_357d6c218c.ipynb (+ .sha256)

Colab Free-Tier & Parallel Execution Guarantees:
  - No 'machine_shape': 'hm' metadata lock-in (runs on standard 2-vCPU / 12.7 GB RAM Colab Free Tier
    as well as multi-core Colab Pro/Ultra runtimes).
  - Concurrent subprocess.Popen launch of both solvers with --parallel-share (1 + 1 = 2 vCPUs on Free Tier).
  - Strict epistemic separation of proven certificates vs 'ONERI' unverified records.
Zero assert (python3 -O safe), zero ASCII 36, zero hardcoded host paths.
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from typing import Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
NB_DIR = REPO_ROOT / "notebooks"


def make_markdown_cell(lines: list) -> dict:
    return {
        "cell_type": "markdown",
        "id": hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()[:12],
        "metadata": {},
        "source": [line + "\n" for line in lines],
    }


def make_code_cell(code: str, tag: str) -> dict:
    src = code.splitlines(keepends=True)
    return {
        "cell_type": "code",
        "execution_count": None,
        "id": hashlib.sha256((tag + code[:64]).encode("utf-8")).hexdigest()[:12],
        "metadata": {},
        "outputs": [],
        "source": src,
    }


def build_unified_parallel_notebook() -> Tuple[str, str]:
    sh_path = TOOLS_DIR / "shannon_c7_5_v47_mulayimabi98_strat_357d6c218c.py"
    rm_path = TOOLS_DIR / "ramsey_r3_10_v47_mulayimabi98_strat_357d6c218c.py"
    nb_path = NB_DIR / "colab_parallel_shannon_c7_5_ramsey_r3_10_v47_mulayimabi98_strat_357d6c218c.ipynb"

    sh_src = sh_path.read_text(encoding="utf-8")
    rm_src = rm_path.read_text(encoding="utf-8")
    if chr(36) in sh_src or chr(36) in rm_src:
        raise RuntimeError("Forbidden currency symbol in solver source")

    overview_lines = [
        "# STRAT-357D6C218C v47 (mulayimabi98 / Carbon) - Unified Parallel Colab Free-Tier Notebook: Shannon C_7^5 & Ramsey R(3, 10; 40)",
        "",
        "- **Package:** `STRAT-357D6C218C` | **Account:** `mulayimabi98@gmail.com` | **Model:** `Carbon` | **Seed:** `2026122147`",
        "- **Colab Free-Tier Compatible:** Standard `2-vCPU` / `12.7 GB RAM` runtime (zero `machine_shape: hm` lock-in).",
        "- **True Single-Notebook Parallel Execution:** Launches Shannon `C_7^5` (`>= 368` target) and Ramsey `R(3, 10; 40)` (`I_10 = 0` target) concurrently via `subprocess.Popen` with `--parallel-share` (`1 + 1 = 2` workers on Free-Tier CPU).",
        "- **Zero-Overlap Shannon `C_7^5` Stages:** 30-Basin Lee-367 Atlas Extension (`B22..B29`, `280/280` new adjacent 2-slabs -> `[1050, 3150, 4200, 2100]`), HiGHS LP `alpha_LP(Q(u)) = 54.0` Polyhedral Barrier + CP-SAT on 6 open `U_14` quotients, 6 brand-new `Aut(C_7^5)` subgroups (orders `28, 28, 56, 84, 84, 168`), 8 `B22..B29` Punctured `3x6x7^3` cavities, and 30-Basin C++17 OpenMP 3D-Tube ILS.",
        "- **Zero-Overlap Ramsey `R(3, 10; 40)` Stages:** Remaining `54 x 2 = 108` non-zero-remainder (`1 <= i10_base <= 3`) 2-vertex Dual-Engine Master-Column closures (completing `198/198` models across `v46+v47`), exhaustive `780/780` 2-vertex `|E'| >= 178` Dual-Engine closure (`649` INFEASIBLE + `131` OPTIMAL), C++17 OpenMP `|E'| >= 178` `V41_UNRES_177` 2v + Degree-8 3v sweep, and C++17 Multi-Start Ruin-and-Recreate Tabu.",
        "- **Strict `'ONERI'` Separation:** Every unverified open target and non-`OPTIMAL` (`lb < ub` or guard-hit) sub-run is tagged `'ONERI'` and separated into `strat_357d6c218c_oneri_unverified.json`.",
    ]

    telemetry_code = (
        "import os, platform, subprocess, sys, time\n"
        "SEED = 2026122147\n"
        "START_TS = time.time()\n"
        "print('Colab Free-Tier Parallel Ready | Host:', platform.node(), 'CPUs:', os.cpu_count(), 'Python:', platform.python_version())\n"
        "print('Deterministic Seed:', SEED)\n"
        "for pkg in ('ortools', 'scipy'):\n"
        "    try:\n"
        "        __import__(pkg)\n"
        "    except ImportError:\n"
        "        subprocess.check_call([sys.executable, '-m', 'pip', 'install', '-q', pkg])\n"
        "import ortools, scipy\n"
        "print('OR-Tools:', ortools.__version__, '| SciPy (HiGHS):', scipy.__version__)\n"
    )

    source_cell = (
        "SHANNON_SOLVER_SOURCE = " + json.dumps(sh_src) + "\n"
        "RAMSEY_SOLVER_SOURCE = " + json.dumps(rm_src) + "\n"
        "with open('shannon_v47.py', 'w', encoding='utf-8') as f:\n"
        "    f.write(SHANNON_SOLVER_SOURCE)\n"
        "with open('ramsey_v47.py', 'w', encoding='utf-8') as f:\n"
        "    f.write(RAMSEY_SOLVER_SOURCE)\n"
        "print('Wrote self-contained solvers | Shannon bytes:', len(SHANNON_SOLVER_SOURCE), '| Ramsey bytes:', len(RAMSEY_SOLVER_SOURCE))\n"
    )

    parallel_run_code = (
        "import json, subprocess, sys, threading, time\n"
        "SH_OUT = 'strat_357d6c218c_shannon_c7_5_v47_mulayimabi98_colab_live.json'\n"
        "RM_OUT = 'strat_357d6c218c_ramsey_r3_10_v47_mulayimabi98_colab_live.json'\n"
        "ONERI_OUT = 'strat_357d6c218c_oneri_unverified.json'\n"
        "times = {}\n"
        "def run_proc(key, cmd):\n"
        "    t_s = time.time()\n"
        "    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)\n"
        "    out_s, err_s = p.communicate()\n"
        "    t_e = time.time()\n"
        "    times[key] = {'rc': p.returncode, 'start': t_s, 'end': t_e, 'wall_s': round(t_e - t_s, 3), 'stderr_tail': (err_s or '')[-1000:]}\n"
        "t_p0 = time.time()\n"
        "th_sh = threading.Thread(target=run_proc, args=('shannon', [sys.executable, '-O', 'shannon_v47.py', '--parallel-share', '--out', SH_OUT]))\n"
        "th_rm = threading.Thread(target=run_proc, args=('ramsey', [sys.executable, '-O', 'ramsey_v47.py', '--parallel-share', '--out', RM_OUT]))\n"
        "th_sh.start()\n"
        "th_rm.start()\n"
        "th_sh.join()\n"
        "th_rm.join()\n"
        "parallel_wall_s = round(time.time() - t_p0, 3)\n"
        "if times['shannon']['rc'] != 0 or times['ramsey']['rc'] != 0:\n"
        "    raise RuntimeError(f'Parallel solver failure: {times}')\n"
        "sh_doc = json.loads(open(SH_OUT, encoding='utf-8').read())\n"
        "rm_doc = json.loads(open(RM_OUT, encoding='utf-8').read())\n"
        "oneri_sh = sh_doc.pop('oneri_unverified_records', [])\n"
        "oneri_rm = rm_doc.pop('oneri_unverified_records', [])\n"
        "all_oneri = list(oneri_sh) + list(oneri_rm)\n"
        "sh_doc['oneri_separated_count'] = len(oneri_sh)\n"
        "rm_doc['oneri_separated_count'] = len(oneri_rm)\n"
        "open(SH_OUT, 'w', encoding='utf-8').write(json.dumps(sh_doc, indent=2) + '\\n')\n"
        "open(RM_OUT, 'w', encoding='utf-8').write(json.dumps(rm_doc, indent=2) + '\\n')\n"
        "open(ONERI_OUT, 'w', encoding='utf-8').write(json.dumps({'paket_kodu': 'STRAT-357D6C218C', 'etiket': 'ONERI', 'oneri_record_count': len(all_oneri), 'records': all_oneri}, indent=2) + '\\n')\n"
        "summary_json = {\n"
        "    'hedef': {'shannon_c7_5_codewords_target': '>= 368', 'ramsey_r3_10_n40_i10_target': 0},\n"
        "    'bulunan': {\n"
        "        'shannon_best_lower_bound': sh_doc['best_witness_verification']['size'],\n"
        "        'shannon_distinct_367_basins': 30 + len(sh_doc.get('newly_harvested_distinct_367_witnesses', [])),\n"
        "        'ramsey_best_177edge_deg9_I10': rm_doc['best_deg9_verification']['exact_I10'],\n"
        "        'ramsey_best_177edge_unres_I10': rm_doc['best_unrestricted_verification']['exact_I10'],\n"
        "        'ramsey_exact_min_178edge_2v_deg9_I10': rm_doc['stage2a_all780_deg9_178edge_dual_master_column']['global_min_178edge_deg9_i10'],\n"
        "    },\n"
        "    'dogrulanan': {\n"
        "        'shannon_30basin_1_2_3_4_slabs_infeasible': sh_doc['stage1_b22_to_b29_2slab_and_30basin_decoupling']['decoupled_b22_b29_multi_hyperplane_closure']['cumulative_30basin_1_2_3_4_slabs'],\n"
        "        'ramsey_rem1to3_2v_models_optimal': rm_doc['stage1_remaining_54_deg9_rem1to3_dual_master_column']['optimal_count'],\n"
        "        'ramsey_178edge_2v_infeasible_of_780': rm_doc['stage2a_all780_deg9_178edge_dual_master_column']['total_178edge_infeasible_pairs'],\n"
        "        'oneri_separated_records': len(all_oneri),\n"
        "    },\n"
        "    'birim_tuketimi': {\n"
        "        'parallel_wall_s': parallel_wall_s,\n"
        "        'shannon_wall_s': times['shannon']['wall_s'],\n"
        "        'ramsey_wall_s': times['ramsey']['wall_s'],\n"
        "    },\n"
        "}\n"
        "print(json.dumps(summary_json, indent=2))\n"
    )

    nb = {
        "cells": [
            make_markdown_cell(overview_lines),
            make_code_cell(telemetry_code, "telemetry_v47_mula"),
            make_code_cell(source_cell, "sources_v47_mula"),
            make_code_cell(parallel_run_code, "parallel_run_v47_mula"),
        ],
        "metadata": {
            "kernelspec": {
                "display_name": "Python 3",
                "language": "python",
                "name": "python3",
            },
            "language_info": {
                "name": "python",
                "version": "3.12.0",
            },
            "colab": {
                "provenance": [],
                "include_colab_link": False,
            },
        },
        "nbformat": 4,
        "nbformat_minor": 5,
    }

    NB_DIR.mkdir(parents=True, exist_ok=True)
    text = json.dumps(nb, indent=2, ensure_ascii=False) + "\n"
    if chr(36) in text:
        raise RuntimeError("Forbidden currency symbol in generated notebook")
    nb_path.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(nb_path.read_bytes()).hexdigest()
    sidecar = pathlib.Path(str(nb_path) + ".sha256")
    sidecar.write_text(f"{digest}  {nb_path.name}\n", encoding="utf-8")
    return nb_path.name, digest


def main() -> int:
    name, digest = build_unified_parallel_notebook()
    print(json.dumps({"unified_parallel_notebook": {"path": name, "sha256": digest}}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
