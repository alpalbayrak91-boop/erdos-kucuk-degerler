#!/usr/bin/env python3
"""
Generates two reproducible nbformat 4.5 Colab notebooks for STRAT-5C8A487F8E v39 (veira8897):
  1. notebooks/colab_shannon_c7_5_v39_veira8897_strat_5c8a487f8e.ipynb (+ .sha256)
  2. notebooks/colab_ramsey_r3_10_v39_veira8897_strat_5c8a487f8e.ipynb (+ .sha256)
"""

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
        "SEED = 2026121839\n"
        "START_TS = time.time()\n"
        "print('Host:', platform.node(), 'CPUs:', os.cpu_count())\n"
        "print('Seed:', SEED)\n"
        "try:\n"
        "    import ortools\n"
        "    print('OR-Tools:', ortools.__version__)\n"
        "except ImportError:\n"
        "    subprocess.check_call(['pip', 'install', '-q', 'ortools'])\n"
    )

    run_code = (
        f"with open('{script_path.name}', 'w', encoding='utf-8') as f:\n"
        f"    f.write(SOLVER_SOURCE)\n"
        f"import subprocess, sys\n"
        f"res = subprocess.run([sys.executable, '{script_path.name}', '{out_json_name}'], check=True)\n"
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
    shannon_nb = NB_DIR / "colab_shannon_c7_5_v39_veira8897_strat_5c8a487f8e.ipynb"
    ramsey_nb = NB_DIR / "colab_ramsey_r3_10_v39_veira8897_strat_5c8a487f8e.ipynb"

    d1 = write_notebook(
        shannon_nb,
        "STRAT-5C8A487F8E v39 (veira8897) - Shannon C_7^5 CP-SAT + LNS + C++17 OpenMP ILS",
        [
            "- **Package:** STRAT-5C8A487F8E | **Account:** veira8897 | **Seed:** 2026121839",
            "- **Target:** alpha(C_7^5) >= 368 (best known verified witness: 367)",
            "- **Zero-Overlap Stages:**",
            "  1. 6 quotient CP-SAT models (5 brand-new subgroups + v38 open D7_x_Z2_palin_order28_shift12321 reopened on 8-vCPU)",
            "  2. 6 brand-new LNS CP-SAT slices around the verified 367 witness",
            "  3. C++17 OpenMP 2/3/4-swap cavity ILS with distinct-367 harvesting",
        ],
        TOOLS_DIR / "shannon_c7_5_v39_veira8897_strat_5c8a487f8e.py",
        "strat_5c8a487f8e_shannon_c7_5_v39_veira8897_colab_live.json",
    )

    d2 = write_notebook(
        ramsey_nb,
        "STRAT-5C8A487F8E v39 (veira8897) - Ramsey R(3,10) n=40 Cayley + CEGAR CP-SAT + Tabu",
        [
            "- **Package:** STRAT-5C8A487F8E | **Account:** veira8897 | **Seed:** 2026121839",
            "- **Target:** Triangle-free 40-vertex graph with I_10 = 0 (best known n=40: deg<=9 I_10=20, unrestricted I_10=17)",
            "- **Zero-Overlap Stages:**",
            "  1. 100% exhaustive C++17 OpenMP Cayley-40 scan over Q_8 x Z_5 and Z_10 x Z_2 x Z_2 (4 <= deg <= 9)",
            "  2. 6 new CEGAR CP-SAT windows (5-vertex rank5_9..rank8_12 and 6-vertex rank0_5, rank1_6)",
            "  3. C++17 OpenMP multi-start tabu + double-swap search with incremental triangle self-test",
        ],
        TOOLS_DIR / "ramsey_r3_10_v39_veira8897_strat_5c8a487f8e.py",
        "strat_5c8a487f8e_ramsey_r3_10_v39_veira8897_colab_live.json",
    )

    print(json.dumps({
        "shannon_notebook": {"path": str(shannon_nb), "sha256": d1},
        "ramsey_notebook": {"path": str(ramsey_nb), "sha256": d2},
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
