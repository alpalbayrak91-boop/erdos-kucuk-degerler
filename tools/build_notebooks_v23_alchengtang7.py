#!/usr/bin/env python3
"""Builds the two self-contained Colab Pro/Ultra L4 GPU .ipynb notebooks for
STRAT-4AA0B76925 v23 (alchengtang7).
"""
from __future__ import annotations

import json
import pathlib

REPO = pathlib.Path(__file__).resolve().parents[1]


def make_notebook(title: str, description: str, script_path: pathlib.Path, out_path: pathlib.Path) -> None:
    code_lines = script_path.read_text(encoding="utf-8").splitlines(keepends=True)
    nb = {
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {
            "kernelspec": {
                "display_name": "Python 3",
                "language": "python",
                "name": "python3",
            },
            "language_info": {"name": "python", "version": "3.12"},
            "accelerator": "GPU",
            "colab": {
                "provenance": [],
                "gpuType": "L4",
                "machine_shape": "hm",
            },
        },
        "cells": [
            {
                "cell_type": "markdown",
                "metadata": {},
                "source": [f"# {title}\n\n", description],
            },
            {
                "cell_type": "code",
                "execution_count": None,
                "metadata": {},
                "outputs": [],
                "source": [
                    "!pip -q install ortools\n",
                    "!nvidia-smi --query-gpu=name,memory.total --format=csv,noheader\n",
                    "import os, ortools, torch\n",
                    "print('CPUs:', os.cpu_count(), 'OR-Tools:', ortools.__version__, 'CUDA:', torch.cuda.is_available())\n",
                ],
            },
            {
                "cell_type": "code",
                "execution_count": None,
                "metadata": {},
                "outputs": [],
                "source": code_lines,
            },
        ],
    }
    out_path.write_text(json.dumps(nb, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


def main() -> None:
    make_notebook(
        title="STRAT-4AA0B76925 (v23): Shannon C_7^5 (>=368) Z_5 Cyclic-Shift & 14-Class Z_7-Translation Quotient CP-SAT/Tabu",
        description=(
            "Live Colab Pro/Ultra NVIDIA L4 GPU notebook for Shannon capacity lower bound on C_7^{boxtimes 5} "
            "(target >= 368 codewords). Explores two symmetry-quotient regimes: "
            "(1) Z_5 cyclic coordinate-shift quotient (3,178 orbits + 3 fixed points; target 5*73+3=368), and "
            "(2) all 14 Aut(C_7^5)-inequivalent Z_7-translation quotients C_7^5 / <a> (2,401 vertices; target 53*7=371)."
        ),
        script_path=REPO / "tools" / "colab_shannon_c7_5_v23_alchengtang7.py",
        out_path=REPO / "notebooks" / "colab_shannon_c7_5_z5_z7_quotients_v23_alchengtang7.ipynb",
    )
    make_notebook(
        title="STRAT-4AA0B76925 (v23): Ramsey R(3,10;40) Exact Z_10 (4-Orbit) & Z_8 (5-Orbit) CEGAR CP-SAT + 2-Edge Swap PT",
        description=(
            "Live Colab Pro/Ultra NVIDIA L4 GPU notebook for Ramsey R(3,10) on n=40 vertices "
            "(necessary bounds 4 <= deg(v) <= 9 from R(3,9)=36). Runs exact CEGAR CP-SAT over "
            "all Z_10-invariant (80-var) and Z_8-invariant (100-var) triangle-free graphs on n=40, "
            "plus 12-thread C++17 OpenMP coupled 2-edge swap Parallel Tempering."
        ),
        script_path=REPO / "tools" / "colab_ramsey_r3_10_v23_alchengtang7.py",
        out_path=REPO / "notebooks" / "colab_ramsey_r3_10_z10_z8_cegar_v23_alchengtang7.ipynb",
    )


if __name__ == "__main__":
    main()
