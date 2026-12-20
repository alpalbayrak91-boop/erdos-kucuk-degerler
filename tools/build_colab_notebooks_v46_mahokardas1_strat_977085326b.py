#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
Generates two self-contained Google Colab FREE-TIER compatible nbformat 4.5 notebooks
for STRAT-977085326B (v46_mahokardas1, mahokardas1@gmail.com / Karbon):
  1. notebooks/colab_shannon_c7_5_v46_mahokardas1_strat_977085326b.ipynb (+ .sha256)
  2. notebooks/colab_ramsey_r3_10_v46_mahokardas1_strat_977085326b.ipynb (+ .sha256)

Colab Free-Tier Compatibility Guarantees:
  - No 'machine_shape': 'hm' metadata lock-in (runs on standard 2-vCPU / 12.7 GB RAM Colab Free Tier
    as well as multi-core Colab Pro/Ultra runtimes).
  - Self-contained solver & C++17 OpenMP auto-compilation, automatic ortools install,
    and strict separation of proven certificates vs 'ACIK' unverified records.
Zero assert (python3 -O safe), zero ASCII 36 (KURAL-3), zero hardcoded host paths.
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys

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


def write_notebook(
    out_path: pathlib.Path,
    title: str,
    overview_lines: list,
    script_path: pathlib.Path,
    out_json_name: str,
    acik_json_name: str,
) -> str:
    script_src = script_path.read_text(encoding="utf-8")
    if chr(36) in script_src:
        raise RuntimeError(f"KURAL-3 violation in {script_path}")

    telemetry_code = (
        "import os, platform, subprocess, time\n"
        "SEED = 2026122046\n"
        "START_TS = time.time()\n"
        "print('Colab Free-Tier Ready | Host:', platform.node(), 'CPUs:', os.cpu_count(), 'Python:', platform.python_version())\n"
        "print('Deterministic Seed:', SEED)\n"
        "try:\n"
        "    import ortools\n"
        "    print('OR-Tools:', ortools.__version__)\n"
        "except ImportError:\n"
        "    subprocess.check_call(['pip', 'install', '-q', 'ortools'])\n"
    )

    source_cell = (
        "SOLVER_SOURCE = " + json.dumps(script_src) + "\n"
        "print('Loaded self-contained solver bytes:', len(SOLVER_SOURCE))\n"
    )

    run_and_split_code = (
        "import json, subprocess, sys\n"
        f"with open('{script_path.name}', 'w', encoding='utf-8') as f:\n"
        "    f.write(SOLVER_SOURCE)\n"
        f"res = subprocess.run([sys.executable, '{script_path.name}', '--out', '{out_json_name}'], check=True)\n"
        f"doc = json.loads(open('{out_json_name}', encoding='utf-8').read())\n"
        "acik_recs = doc.get('acik_unverified_records', [])\n"
        f"with open('{acik_json_name}', 'w', encoding='utf-8') as uf:\n"
        "    json.dump({'paket_kodu': 'STRAT-977085326B', 'etiket': 'ACIK', 'count': len(acik_recs), 'records': acik_recs}, uf, indent=2)\n"
        "print('Return code:', res.returncode, 'ACIK count:', len(acik_recs), 'elapsed_s:', round(time.time() - START_TS, 2))\n"
    )

    nb = {
        "cells": [
            make_markdown_cell([f"# {title}", ""] + overview_lines),
            make_code_cell(telemetry_code, "telemetry_v46"),
            make_code_cell(source_cell, "source_v46"),
            make_code_cell(run_and_split_code, "run_and_split_v46"),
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
        raise RuntimeError(f"KURAL-3 violation in generated notebook {out_path}")
    out_path.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(out_path.read_bytes()).hexdigest()
    sidecar = pathlib.Path(str(out_path) + ".sha256")
    sidecar.write_text(f"{digest}  {out_path.name}\n", encoding="utf-8")
    return digest


def main() -> int:
    shannon_nb = NB_DIR / "colab_shannon_c7_5_v46_mahokardas1_strat_977085326b.ipynb"
    ramsey_nb = NB_DIR / "colab_ramsey_r3_10_v46_mahokardas1_strat_977085326b.ipynb"

    d1 = write_notebook(
        shannon_nb,
        "STRAT-977085326B v46 (mahokardas1 / Karbon) - Shannon C_7^5 22-Basin Atlas Extension (B14..B21), Deep U_6 & 4 New Aut Subgroups (Colab Free-Tier Ready)",
        [
            "- **Package:** STRAT-977085326B | **Account:** mahokardas1@gmail.com | **Model:** Karbon (Gemini 4 Carbon) | **Seed:** 2026122046",
            "- **Colab Free-Tier Compatible:** Standard 2-vCPU / 12.7 GB RAM compatible (no paid `hm` machine_shape lock-in).",
            "- **Target:** alpha(C_7^5) >= 368 (unverified open target marked `'ACIK'`).",
            "- **Zero-Overlap Stages:**",
            "  1. 22-Basin Atlas Extension: Close all 280 untested adjacent 2-slabs of newly harvested B_14..B_21 (cumulative 22-basin atlas: 770/770 1-slabs, 2310/2310 2-slabs, 3080/3850 3-slabs, 1540/3850 4-slabs)",
            "  2. Deep 15s CP-SAT attack on all 6 open full-support U_14 Z_7-quotients + 4 brand-new Aut(C_7^5) subgroups (orders 14, 42, 56, 168)",
            "  3. 8 brand-new B_14..B_21 Punctured 3x6x7^3 cavities + 3 deep 15s Full 3x7 SLAB_WIDTH=3 runs + 22-Basin C++17 OpenMP 3D-Tube ILS",
        ],
        TOOLS_DIR / "shannon_c7_5_v46_mahokardas1_strat_977085326b.py",
        "strat_977085326b_shannon_c7_5_v46_mahokardas1_colab_live.json",
        "strat_977085326b_shannon_acik.json",
    )

    d2 = write_notebook(
        ramsey_nb,
        "STRAT-977085326B v46 (mahokardas1 / Karbon) - Ramsey R(3,10; 40) Non-Zero-Remainder 2v Dual-Engine, Exact 5v Master-Column & Ruin-Recreate Tabu (Colab Free-Tier Ready)",
        [
            "- **Package:** STRAT-977085326B | **Account:** mahokardas1@gmail.com | **Model:** Karbon (Gemini 4 Carbon) | **Seed:** 2026122046",
            "- **Colab Free-Tier Compatible:** Standard 2-vCPU / 12.7 GB RAM compatible (no paid `hm` machine_shape lock-in).",
            "- **Target:** 40-vertex triangle-free graph with I_10 = 0 (unverified open target marked `'ACIK'`).",
            "- **Zero-Overlap Stages:**",
            "  1. Exact Dual-Engine (Bitset + OR-Tools CP-SAT Master-Column IP) closure of 96 non-zero-remainder (1 <= i10_base <= 3) 2-vertex pairs",
            "  2. Exact C++17 OpenMP 5-Vertex (180-free-edge) Master-Column closure across all 310 triangle-free 5v topologies on irreducible 5v hitting sets",
            "  3. C++17 OpenMP Multi-Start Vertex-Ruin-and-Recreate + 2-Chord Kempe Tabu Search (25s budget) with 100-step incremental triangle self-test",
        ],
        TOOLS_DIR / "ramsey_r3_10_v46_mahokardas1_strat_977085326b.py",
        "strat_977085326b_ramsey_r3_10_v46_mahokardas1_colab_live.json",
        "strat_977085326b_ramsey_acik.json",
    )

    print(json.dumps({
        "shannon_notebook": {"path": str(shannon_nb.name), "sha256": d1},
        "ramsey_notebook": {"path": str(ramsey_nb.name), "sha256": d2},
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
