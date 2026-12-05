#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Verifier and OEIS b-file exporter for Interval Transversal Matroid sequences:
  - B(0..22): Bases of the transversal matroid of all nonempty subintervals [a, d] of {1..n} (offset 0)
  - P(1..22): Cut-connected (straddle-complete) bases (OEIS-41517-CB191B-1, offset 1)
  - S(1..22): Dulmage-Mendelsohn irreducible (proper-tight-free) bases (OEIS-41517-CB191B-2, offset 1)
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import shutil
import subprocess
import tempfile
from typing import Dict, List, Optional, Sequence

B_1_22: List[int] = [
    1,
    3,
    18,
    171,
    2262,
    38575,
    806760,
    19991562,
    572509234,
    18595355384,
    675135880692,
    27083907996690,
    1189254260323002,
    56714769903487713,
    2918306196326802712,
    161122519116897676248,
    9499168921065385601310,
    595529502918854110031088,
    39556265805830235790743310,
    2774668929868546155372718668,
    204943431951527147314451273298,
    15898513738622219628955096449861,
]

P_1_22: List[int] = [
    1,
    2,
    13,
    134,
    1882,
    33453,
    719927,
    18201170,
    528814642,
    17360851711,
    635481217644,
    25656827832808,
    1132401875694731,
    54232074219086103,
    2800427694532533037,
    155078596872501836725,
    9166458947287685365446,
    575962492650658907195114,
    38332122322636194367892878,
    2693505365536992366289208011,
    199259158106923794298297472113,
    15479239680017123939138624777382,
]

S_1_22: List[int] = [
    1,
    0,
    1,
    9,
    117,
    1989,
    41748,
    1041384,
    30055673,
    984086775,
    36009042537,
    1455245368738,
    64339687416513,
    3087773482108041,
    159807346479052647,
    8869999981119615369,
    525479502957814148727,
    33089853648647050818558,
    2206804119314153771360592,
    155370335459395726147725384,
    11515043134555645024487955366,
    896070706999801743246753358017,
]

EXPECTED_P14_SHA256 = "ca01be67433cdc3e3af441e3e5478f3b8fc71a8bda60d1b861cd228a6333b55f"
EXPECTED_S12_SHA256 = "292fd74ed5eba8ed5ed3e73ebebfa8db220ef4fe7ba2f53bdfba9678a3f7a3e2"


def canonical_terms_sha256(terms: Sequence[int]) -> str:
    payload = json.dumps([int(x) for x in terms], separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def format_bfile(terms: Sequence[int], offset: int) -> str:
    lines = [f"{offset + idx} {val}" for idx, val in enumerate(terms)]
    return "\n".join(lines) + "\n"


def verify_mathematical_invariants(
    b_seq: Sequence[int], p_seq: Sequence[int], s_seq: Sequence[int]
) -> Dict[str, object]:
    n = len(b_seq)
    assert len(p_seq) == n and len(s_seq) == n, "Sequence length mismatch"

    b_pad = [1] + list(b_seq)
    p_recomp = [0] * (n + 1)
    for k in range(1, n + 1):
        p_recomp[k] = b_pad[k] - sum(p_recomp[j] * b_pad[k - j] for j in range(1, k))
        assert p_recomp[k] == p_seq[k - 1], f"Convolution mismatch at n={k}"

    for k in range(1, n + 1):
        b_k, p_k, s_k = b_seq[k - 1], p_seq[k - 1], s_seq[k - 1]
        assert 0 <= s_k <= p_k <= b_k, f"Ordering violation at n={k}"
        if k >= 2:
            assert s_k < p_k < b_k, f"Strict ordering violation at n={k}"

    p14_sha = canonical_terms_sha256(p_seq[:14])
    s12_sha = canonical_terms_sha256(s_seq[:12])
    assert p14_sha == EXPECTED_P14_SHA256, f"P(1..14) SHA mismatch: {p14_sha}"
    assert s12_sha == EXPECTED_S12_SHA256, f"S(1..12) SHA mismatch: {s12_sha}"

    return {
        "status": "PASS",
        "max_n": n,
        "P_1_14_sha256": p14_sha,
        "S_1_12_sha256": s12_sha,
        "B_0_22_sha256": canonical_terms_sha256([1] + list(b_seq)),
        "P_1_22_sha256": canonical_terms_sha256(p_seq),
        "S_1_22_sha256": canonical_terms_sha256(s_seq),
        "ratio_P22_over_B22": round(p_seq[-1] / b_seq[-1], 8),
        "ratio_S22_over_P22": round(s_seq[-1] / p_seq[-1], 8),
        "digits_B22": len(str(b_seq[-1])),
        "digits_P22": len(str(p_seq[-1])),
        "digits_S22": len(str(s_seq[-1])),
    }


def export_bfiles(out_dir: pathlib.Path) -> Dict[str, Dict[str, object]]:
    out_dir.mkdir(parents=True, exist_ok=True)
    specs = [
        ("oeis_bfile_B_interval_matroid_bases_n0_22.txt", [1] + B_1_22, 0),
        ("oeis_bfile_P_cut_connected_bases_n1_22.txt", P_1_22, 1),
        ("oeis_bfile_S_dm_irreducible_bases_n1_22.txt", S_1_22, 1),
    ]
    manifest: Dict[str, Dict[str, object]] = {}
    for fname, terms, offset in specs:
        content = format_bfile(terms, offset)
        fpath = out_dir / fname
        fpath.write_text(content, encoding="utf-8")
        manifest[fname] = {
            "offset": offset,
            "count": len(terms),
            "bytes": len(content.encode("utf-8")),
            "sha256": hashlib.sha256(content.encode("utf-8")).hexdigest(),
        }
    return manifest


def run_c_solver_smoke(c_source: pathlib.Path, max_n: int = 14) -> Dict[str, object]:
    gcc_bin = shutil.which("gcc")
    if gcc_bin is None:
        return {"skipped": True, "reason": "gcc_not_found"}
    dirs: List[Optional[str]] = [None, str(c_source.resolve().parent)]
    last_err: Optional[Exception] = None
    for d in dirs:
        try:
            with tempfile.TemporaryDirectory(dir=d) as td:
                bin_path = pathlib.Path(td) / "ps_solver_test"
                subprocess.run(
                    [gcc_bin, "-O3", "-std=c11", "-fopenmp", str(c_source), "-o", str(bin_path)],
                    check=True,
                    capture_output=True,
                    text=True,
                )
                proc = subprocess.run(
                    [str(bin_path), str(max_n), str(max_n)],
                    check=True,
                    capture_output=True,
                    text=True,
                )
                data = json.loads(proc.stdout)
                assert data["B"] == B_1_22[:max_n], "C solver B mismatch"
                assert data["P"] == P_1_22[:max_n], "C solver P mismatch"
                assert data["S"] == S_1_22[:max_n], "C solver S mismatch"
                return {
                    "smoke_max_n": max_n,
                    "peak_inner_p": data["peak_inner_p"],
                    "peak_inner_s": data["peak_inner_s"],
                }
        except (PermissionError, OSError) as exc:
            last_err = exc
            continue
    raise RuntimeError(f"Unable to compile/run C smoke test: {last_err}")


if __name__ == "__main__":
    inv = verify_mathematical_invariants(B_1_22, P_1_22, S_1_22)
    out_dir = pathlib.Path("data")
    bfiles = export_bfiles(out_dir)
    c_src = pathlib.Path("ps_bfile_n22_slack_envelope_solver.c")
    if not c_src.exists():
        c_src = pathlib.Path("tools/ps_bfile_n22_slack_envelope_solver.c")
    smoke = run_c_solver_smoke(c_src, max_n=14) if c_src.exists() else {"skipped": True}
    print(json.dumps({"invariants": inv, "bfiles": bfiles, "c_smoke": smoke}, indent=2))
