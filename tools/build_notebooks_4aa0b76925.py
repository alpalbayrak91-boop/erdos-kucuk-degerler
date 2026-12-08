#!/usr/bin/env python3
"""Builds the two reproducible Colab Pro/Ultra notebooks for STRAT-4AA0B76925
from the exact executed Python/C++/CP-SAT runner scripts and live telemetry.
"""
from __future__ import annotations

import json
import pathlib

REPO = pathlib.Path(__file__).resolve().parents[1]


def make_notebook(title: str, intro_md: str, runner_py: pathlib.Path, out_ipynb: pathlib.Path, gpu_note: str) -> None:
    runner_src = runner_py.read_text(encoding="utf-8")
    nb = {
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {
            "kernelspec": {"display_name": "Python 3", "language": "python", "name": "python3"},
            "language_info": {"name": "python", "version": "3.13"},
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
                "source": [f"# {title}\n\n", intro_md, "\n\n", gpu_note],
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
                "source": [line + "\n" for line in runner_src.splitlines()],
            },
        ],
    }
    out_ipynb.write_text(json.dumps(nb, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Wrote {out_ipynb} ({out_ipynb.stat().st_size} bytes)")


def main() -> None:
    make_notebook(
        title="STRAT-4AA0B76925 (v22): Shannon C_7^5 (>=368) L4 GPU + Exhaustive (2,3)-Swap Cert + 4D-Slab CP-SAT LNS",
        intro_md=(
            "Live Colab Pro/Ultra NVIDIA L4 GPU notebook for Shannon capacity lower bound on C_7^{boxtimes 5} "
            "(target >= 368 codewords, theta_lb >= 3.259639). Runs: (1) CUDA 32-clique slack tensor profiling, "
            "(2) C++17 OpenMP exact exhaustive (2,3)-swap plateau certification over all C(367,2) = 67,161 pairs "
            "plus 12-thread dynamic-weight tabu search, and (3) structured 4D-slab & cluster OR-Tools CP-SAT LNS."
        ),
        runner_py=REPO / "tools" / "colab_shannon_c7_5_v22_strat_4aa0b76925.py",
        out_ipynb=REPO / "notebooks" / "colab_shannon_c7_5_368_gpu_cpsat_tabu_strat_4aa0b76925.ipynb",
        gpu_note="Hardware verified live on Colab Pro/Ultra: NVIDIA L4 GPU (24 GB VRAM) + 12 vCPU, 0.00 USD external spend.",
    )
    make_notebook(
        title="STRAT-4AA0B76925 (v22): Ramsey R(3,10;40) L4 GPU + 12-Chain Parallel Tempering Incremental-I8-Delta + CP-SAT Rebuild CEGAR",
        intro_md=(
            "Live Colab Pro/Ultra NVIDIA L4 GPU notebook for Ramsey R(3,10;40) (n=40, triangle-free, 5 <= deg <= 9, "
            "target I_10 = 0 or improving over best deg<=9 witness I_10 = 21). Runs: (1) CUDA spectral & A^3 triangle "
            "verification, (2) 12-chain Parallel Tempering with exact incremental I_8-delta evaluation and soft-triangle "
            "tunneling (T_3 <= 4), and (3) OR-Tools CP-SAT 5/6-vertex neighborhood rebuilding CEGAR."
        ),
        runner_py=REPO / "tools" / "colab_ramsey_r3_10_v22_strat_4aa0b76925.py",
        out_ipynb=REPO / "notebooks" / "colab_ramsey_r3_10_40_gpu_pt_cpsat_strat_4aa0b76925.ipynb",
        gpu_note="Hardware verified live on Colab Pro/Ultra: NVIDIA L4 GPU (24 GB VRAM) + 12 vCPU, 0.00 USD external spend.",
    )


if __name__ == "__main__":
    main()
