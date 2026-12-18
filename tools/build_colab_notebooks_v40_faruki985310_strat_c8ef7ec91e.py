#!/usr/bin/env python3
"""
Generates two reproducible nbformat 4.5 Colab notebooks for STRAT-C8EF7EC91E v40 (faruki985310@gmail.com / Carbon):
  1. notebooks/colab_shannon_c7_5_v40_faruki985310_strat_c8ef7ec91e.ipynb (+ .sha256)
  2. notebooks/colab_ramsey_r3_10_v40_faruki985310_strat_c8ef7ec91e.ipynb (+ .sha256)
Zero assert, zero ASCII 36, portable paths.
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


def write_notebook(out_path: pathlib.Path, title: str, overview_lines: list, script_path: pathlib.Path, out_json_name: str) -> str:
    script_src = script_path.read_text(encoding="utf-8")
    if chr(36) in script_src:
        raise RuntimeError(f"KURAL-3 violation in {script_path}")

    telemetry_code = (
        "import os, platform, subprocess, time\n"
        "SEED = 2026121840\n"
        "START_TS = time.time()\n"
        "print('Host:', platform.node(), 'CPUs:', os.cpu_count())\n"
        "print('Seed:', SEED)\n"
        "try:\n"
        "    import ortools, pysat\n"
        "    print('OR-Tools:', ortools.__version__)\n"
        "except ImportError:\n"
        "    subprocess.check_call(['pip', 'install', '-q', 'ortools', 'python-sat'])\n"
    )

    run_code = (
        f"with open('{script_path.name}', 'w', encoding='utf-8') as f:\n"
        f"    f.write(SOLVER_SOURCE)\n"
        f"import subprocess, sys\n"
        f"res = subprocess.run([sys.executable, '{script_path.name}', '--out', '{out_json_name}'], check=True)\n"
        f"print('Finished with return code:', res.returncode, 'elapsed_s:', round(time.time() - START_TS, 2))\n"
    )

    source_cell = "SOLVER_SOURCE = " + json.dumps(script_src) + "\nprint('Loaded solver bytes:', len(SOLVER_SOURCE))\n"

    nb = {
        "cells": [
            make_markdown_cell([f"# {title}", ""] + overview_lines),
            make_code_cell(telemetry_code, "telemetry"),
            make_code_cell(source_cell, "source"),
            make_code_cell(run_code, "run"),
        ],
        "metadata": {
            "kernelspec": {
                "display_name": "Python 3",
                "language": "python",
                "name": "python3",
            },
            "language_info": {
                "name": "python",
                "version": "3.11.0",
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
    shannon_nb = NB_DIR / "colab_shannon_c7_5_v40_faruki985310_strat_c8ef7ec91e.ipynb"
    ramsey_nb = NB_DIR / "colab_ramsey_r3_10_v40_faruki985310_strat_c8ef7ec91e.ipynb"

    d1 = write_notebook(
        shannon_nb,
        "STRAT-C8EF7EC91E v40 (faruki985310 / Carbon) - Shannon C_7^5 Multi-Basin CP-SAT + C++17 OpenMP ILS",
        [
            "- **Package:** STRAT-C8EF7EC91E | **Account:** faruki985310@gmail.com | **Colab Pool:** gugilokan7@gmail.com | **Seed:** 2026121840",
            "- **Target:** alpha(C_7^5) >= 368 (best known verified witness: 367 across 6 non-isomorphic Lee-spectrum basins)",
            "- **Zero-Overlap Stages:**",
            "  1. 6 new symmetry subgroups of Aut(C_7^5) = D_7 wr S_5 (Z7xD4, D7xS3_11124, Z7xA4, D7xZ2xZ2_11224, D7xZ2swapxZ2neg4, D7xD3xZ2neg4)",
            "  2. 6 Multi-Basin Non-Isomorphic 367-Witness Recombination Hulls (5 pairwise Lee-R3 hulls + 1 joint 6-basin 18-vertex transition hull)",
            "  3. C++17 OpenMP Guided 2/3/4/5-Swap Cavity ILS seeded across all 6 distinct-Lee-spectrum 367 basins",
        ],
        TOOLS_DIR / "shannon_c7_5_v40_faruki985310_strat_c8ef7ec91e.py",
        "strat_c8ef7ec91e_shannon_c7_5_v40_faruki985310_colab_live.json",
    )

    d2 = write_notebook(
        ramsey_nb,
        "STRAT-C8EF7EC91E v40 (faruki985310 / Carbon) - Ramsey R(3,10) n=40 Exhaustive Bi-Cayley40 + Incremental CaDiCaL195 6v/7v CEGAR",
        [
            "- **Package:** STRAT-C8EF7EC91E | **Account:** faruki985310@gmail.com | **Colab Pool:** gugilokan7@gmail.com | **Seed:** 2026121840",
            "- **Target:** Triangle-free 40-vertex graph with I_10 = 0 (best known n=40: deg<=9 I_10=20, unrestricted I_10=17)",
            "- **Zero-Overlap Stages:**",
            "  1. 100% exhaustive C++17 OpenMP 2-Orbit Bi-Cayley40 census over ALL 5 groups of order 20 (Z20, Z10xZ2, D10, Dic5, F20: 43,212,596 graphs)",
            "  2. Incremental CaDiCaL 1.9.5 + Pre-Seeded I_9/I_8 6-Vertex & 7-Vertex Hard-CEGAR (closing v39's open cegar_6v_rank1_6 timeout + 7v 252-edge windows)",
            "  3. C++17 OpenMP Guided I_10-Hitting Tabu + Double-Swap Search with 100-step incremental triangle self-test",
        ],
        TOOLS_DIR / "ramsey_r3_10_v40_faruki985310_strat_c8ef7ec91e.py",
        "strat_c8ef7ec91e_ramsey_r3_10_v40_faruki985310_colab_live.json",
    )

    print(json.dumps({
        "shannon_notebook": {"path": str(shannon_nb), "sha256": d1},
        "ramsey_notebook": {"path": str(ramsey_nb), "sha256": d2},
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
