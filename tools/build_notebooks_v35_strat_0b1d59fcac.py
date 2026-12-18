#!/usr/bin/env python3
"""
Builds self-contained nbformat 4.5 Google Colab notebooks for STRAT-0B1D59FCAC (v35):
  - notebooks/colab_shannon_c7_5_v35_strat_0b1d59fcac.ipynb
  - notebooks/colab_ramsey_r3_10_v35_strat_0b1d59fcac.ipynb
Portable paths, zero ast.Assert, zero ASCII 36.
"""

from __future__ import annotations

import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
NB_DIR = ROOT / "notebooks"


def make_notebook(title: str, subtitle: str, script_text: str) -> dict:
    return {
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {
            "colab": {
                "name": title,
                "provenance": [],
            },
            "kernelspec": {
                "display_name": "Python 3",
                "name": "python3",
            },
            "language_info": {
                "name": "python",
            },
        },
        "cells": [
            {
                "cell_type": "markdown",
                "id": "header_md",
                "metadata": {},
                "source": [f"# {title}\n", "\n", f"{subtitle}\n"],
            },
            {
                "cell_type": "code",
                "id": "install_deps",
                "metadata": {},
                "execution_count": None,
                "outputs": [],
                "source": [
                    "!pip -q install ortools\n",
                    "import os, platform\n",
                    "print('Python:', platform.python_version(), 'vCPU:', os.cpu_count())\n",
                ],
            },
            {
                "cell_type": "code",
                "id": "run_engine",
                "metadata": {},
                "execution_count": None,
                "outputs": [],
                "source": [line + "\n" for line in script_text.splitlines()],
            },
        ],
    }


def main() -> int:
    NB_DIR.mkdir(parents=True, exist_ok=True)
    specs = [
        (
            "colab_shannon_c7_5_v35_strat_0b1d59fcac.ipynb",
            "STRAT-0B1D59FCAC (v35) - Shannon Capacity C7^5 (>=368) Perm-Quotient CP-SAT + Ball-LNS + Cluster-Cavity",
            "Coordinate-permutation + shift quotient CP-SAT (D5xZ7, Z35, Z21, Z10), localized Lee-ball & cubic LNS CP-SAT, and C++17 OpenMP localized-cluster 3-for-4/4-for-5 cavity search.",
            TOOLS / "shannon_c7_5_v35_strat_0b1d59fcac.py",
        ),
        (
            "colab_ramsey_r3_10_v35_strat_0b1d59fcac.ipynb",
            "STRAT-0B1D59FCAC (v35) - Ramsey R(3,10; 40) Guided n=39 Extension CP-SAT + 4v/5v Hard-CEGAR + Targeted Tabu",
            "I10-guided n=39 R(3,10;39) witness harvest with exact 39-to-40 CP-SAT extension proofs, 4v/5v MHS Hard-CEGAR CP-SAT, and C++17 OpenMP I10-targeted Kempe-swap Tabu.",
            TOOLS / "ramsey_r3_10_v35_strat_0b1d59fcac.py",
        ),
    ]
    for nb_name, title, sub, src_path in specs:
        src_text = src_path.read_text(encoding="utf-8")
        nb = make_notebook(title, sub, src_text)
        out_path = NB_DIR / nb_name
        out_path.write_text(json.dumps(nb, indent=2) + "\n", encoding="utf-8")
        print(f"WROTE {out_path.name} ({out_path.stat().st_size} B)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
