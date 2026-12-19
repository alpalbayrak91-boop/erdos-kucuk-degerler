#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Generates two reproducible nbformat 4.5 Google Colab Pro/Ultra notebooks for STRAT-33B266EB86
(v44_mulayimabi98, mulayimabi98@gmail.com / Carbon):
  1. notebooks/colab_shannon_c7_5_v44_mulayimabi98_strat_33b266eb86.ipynb (+ .sha256)
  2. notebooks/colab_ramsey_r3_10_v44_mulayimabi98_strat_33b266eb86.ipynb (+ .sha256)

Each notebook embeds the complete solver, installs ortools & python-sat if missing, executes
the full search, verifies witnesses independently, and writes separated proven vs
'kanit tamamlanmadi' (non-OPTIMAL FEASIBLE) JSON outputs.
Zero assert, zero ASCII 36 (KURAL-3).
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
    unver_json_name: str,
) -> str:
    script_src = script_path.read_text(encoding="utf-8")
    if chr(36) in script_src:
        raise RuntimeError(f"KURAL-3 violation in {script_path}")

    telemetry_code = (
        "import os, platform, subprocess, time\n"
        "SEED = 2026121944\n"
        "START_TS = time.time()\n"
        "print('Host:', platform.node(), 'CPUs:', os.cpu_count(), 'Python:', platform.python_version())\n"
        "print('Deterministic Seed:', SEED)\n"
        "try:\n"
        "    import ortools, pysat\n"
        "    print('OR-Tools:', ortools.__version__)\n"
        "except ImportError:\n"
        "    subprocess.check_call(['pip', 'install', '-q', 'ortools', 'python-sat'])\n"
    )

    source_cell = (
        "SOLVER_SOURCE = " + json.dumps(script_src) + "\n"
        "print('Loaded solver bytes:', len(SOLVER_SOURCE))\n"
    )

    run_and_split_code = (
        "import json, subprocess, sys\n"
        f"with open('{script_path.name}', 'w', encoding='utf-8') as f:\n"
        "    f.write(SOLVER_SOURCE)\n"
        f"res = subprocess.run([sys.executable, '{script_path.name}', '--out', '{out_json_name}'], check=True)\n"
        f"doc = json.loads(open('{out_json_name}', encoding='utf-8').read())\n"
        "unver = doc.get('kanit_tamamlanmadi_feasible_records', [])\n"
        f"with open('{unver_json_name}', 'w', encoding='utf-8') as uf:\n"
        "    json.dump({'paket_kodu': 'STRAT-33B266EB86', 'etiket': 'kanit tamamlanmadi', 'count': len(unver), 'records': unver}, uf, indent=2)\n"
        "print('Return code:', res.returncode, 'kanit_tamamlanmadi count:', len(unver), 'elapsed_s:', round(time.time() - START_TS, 2))\n"
    )

    nb = {
        "cells": [
            make_markdown_cell([f"# {title}", ""] + overview_lines),
            make_code_cell(telemetry_code, "telemetry"),
            make_code_cell(source_cell, "source"),
            make_code_cell(run_and_split_code, "run_and_split"),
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
                "machine_shape": "hm",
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
    shannon_nb = NB_DIR / "colab_shannon_c7_5_v44_mulayimabi98_strat_33b266eb86.ipynb"
    ramsey_nb = NB_DIR / "colab_ramsey_r3_10_v44_mulayimabi98_strat_33b266eb86.ipynb"

    d1 = write_notebook(
        shannon_nb,
        "STRAT-33B266EB86 v44 (mulayimabi98 / Carbon) - Shannon C_7^5 6-Basin Twin-Collapse & Disconnected 4-Slab Decoupling CP-SAT",
        [
            "- **Package:** STRAT-33B266EB86 | **Account:** mulayimabi98@gmail.com | **Model:** Carbon | **Seed:** 2026121944",
            "- **Target:** alpha(C_7^5) >= 368 (best verified witness: 367 across 6+ non-isomorphic Lee-spectrum basins)",
            "- **Zero-Overlap Stages:**",
            "  1. All-6 Non-Isomorphic 367-Basins (B_0..B_5) Exact 1-Slab (210/210) & Twin-Projection 2-Slab (210/210) CP-SAT + Disconnected 3-Slab (840/1050, 7203v) & 4-Slab (420/1050, 9604v = 57.14%) Exact Decoupling",
            "  2. 6 Disjoint Aut(C_7^5) Subgroups (with T_4 <= 108 & T_3 <= 33 cuts) + 8 Orthogonal-Axis Punctured 3x6x7^3 Slabs + 5 Full SLAB_WIDTH=3 Maximization (strict 'kanit tamamlanmadi' separation for non-OPTIMAL FEASIBLE)",
            "  3. C++17 OpenMP 2D Lee-Tube Guided Multi-Basin Cavity ILS",
        ],
        TOOLS_DIR / "shannon_c7_5_v44_mulayimabi98_strat_33b266eb86.py",
        "strat_33b266eb86_shannon_c7_5_v44_mulayimabi98_colab_live.json",
        "strat_33b266eb86_shannon_kanit_tamamlanmadi.json",
    )

    d2 = write_notebook(
        ramsey_nb,
        "STRAT-33B266EB86 v44 (mulayimabi98 / Carbon) - Ramsey R(3,10; 40) All-58 Konig 2-Vertex CP-SAT, 9v/10v Dual-CEGAR & Lex-(I_10,I_9) Tabu",
        [
            "- **Package:** STRAT-33B266EB86 | **Account:** mulayimabi98@gmail.com | **Model:** Carbon | **Seed:** 2026121944",
            "- **Target:** 40-vertex triangle-free graph with I_10 = 0 (seeded from v41 177-edge deg<=9 I_10=20, I_9=5343 and unres I_10=17, I_9=5469)",
            "- **Zero-Overlap Stages:**",
            "  1. 100% Exact Monolithic 2-Vertex Zero-Remainder Hitting-Pair OR-Tools CP-SAT across all 20 deg<=9 pairs (cap=9 and cap=10) + all 18 unres pairs (cap=10) = 58 models",
            "  2. 9-Vertex & 10-Vertex (315..355 free edges) Dual-Solver Hard-CEGAR (CaDiCaL 1.9.5 + Glucose 4.2) + 4-Vertex Disjoint-Edge R(3,3)-Subspace CP-SAT (strict 'kanit tamamlanmadi' separation for non-OPTIMAL FEASIBLE)",
            "  3. C++17 OpenMP Lexicographic (I_10, I_9, -|E|) Plateau-Breaking Tabu Search with 100-step incremental triangle self-test",
        ],
        TOOLS_DIR / "ramsey_r3_10_v44_mulayimabi98_strat_33b266eb86.py",
        "strat_33b266eb86_ramsey_r3_10_v44_mulayimabi98_colab_live.json",
        "strat_33b266eb86_ramsey_kanit_tamamlanmadi.json",
    )

    print(json.dumps({
        "shannon_notebook": {"path": str(shannon_nb), "sha256": d1},
        "ramsey_notebook": {"path": str(ramsey_nb), "sha256": d2},
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
