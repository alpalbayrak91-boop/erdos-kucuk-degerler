#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency Pure-RUP LRAT verifier for P4 ORB3[16] T5461 U core32 k4_clq4..5 (73/77 -> 75/77)."""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE.parent) not in sys.path:
    sys.path.insert(0, str(HERE.parent))

from tools import verify_zar14x20_w134_n8eq3_p4_t5461_k6_k5c2_k4_0to3_lrat_20261225 as u8
v3 = u8.v3

VerificationError = u8.VerificationError
require = u8.require
replay_pure_rup_lrat = u8.replay_pure_rup_lrat
build_p4_t5461_cnf = u8.build_p4_t5461_cnf


def verify_manifest(manifest_path: Path, replay: bool = True) -> dict[str, Any]:
    repo_root = HERE.parent
    d = json.loads(manifest_path.read_text(encoding='utf-8'))
    require(d.get('schema_version') == 'zar14x20_w134_n8eq3_p4_t5461_k4_4to5_lrat_v1', 'Bad schema_version')
    require(d.get('profile') == '8:3,7:8,6:9' and d.get('orb3_idx') == 16 and d.get('cols3') == [16320, 15420, 13107], 'Header mismatch')
    require(d.get('p4_ap_tight77') == {k: sorted(v) for k, v in u8.P4_AP_TIGHT77.items()}, 'P4_AP_TIGHT77 mismatch')

    pr94_path = repo_root / 'data' / 'zar14x20_w134_n8eq3_p4_t5461_k8_k7_lrat_20261225.json.xz.b64'
    pr94_xz = u8.load_xz_or_b64(pr94_path)
    require(d.get('upstream_pr94_xz_sha256') == hashlib.sha256(pr94_xz).hexdigest(), 'Upstream PR94 SHA-256 mismatch')
    pr94_doc = json.loads(lzma.decompress(pr94_xz).decode('utf-8'))

    cols16 = [16320, 15420, 13107]
    bv = u8.bv
    cf3 = [sum(1 for c in cols16 if (c & t) == t) for t in bv.TRIPLES]
    bt3 = [bv.TRIPLES[i] for i, val in enumerate(cf3) if val >= 2]
    c7_all = [
        m for m in bv.ALL_MASKS[7]
        if all((m & c).bit_count() in u8.P4_AP_TIGHT77['7_8'] for c in cols16)
        and not any((m & t) == t for t in bt3)
    ]
    o4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        o4.setdefault(bv.canon4_w8887(cols16 + [m]), []).append(m)
    surv4 = {min(ms): sorted(ms) for ms in o4.values() if min(ms) in {508, 892, 4303, 12367}}
    core32 = sorted(m for ms in surv4.values() for m in ms)
    require(len(core32) == 32, 'core32 != 32')
    v3.verify_core32_max_clique_4(cols16, core32)

    proofs = d.get('proofs')
    require(isinstance(proofs, list) and len(proofs) == 2, 'Expected exactly 2 proofs (k4_clq4..5)')
    expected_idx = [4, 5]
    stats: Counter = Counter()
    declared_steps = 0
    for pos, pr in enumerate(proofs):
        idx = pr.get('clq_idx')
        require(pr.get('k') == 4 and idx == expected_idx[pos], f'Unexpected proof slot {pr.get("k")}/{idx}')
        expected_clq = [int(x) for x in pr94_doc['remaining_open_clqs_by_k']['4'][idx]]
        require(pr.get('clq') == expected_clq, f'Clique mismatch for k4_clq{idx}')
        require(pr.get('rat_steps') == 0, f'Non-zero RAT steps declared for k4_clq{idx}')
        b64_path = repo_root / pr['xz_b64_file']
        require(b64_path.exists(), f'Missing proof file {b64_path}')
        b64_bytes = b64_path.read_bytes()
        require(len(b64_bytes) == pr['xz_b64_bytes'], f'b64 byte size mismatch for k4_clq{idx}')
        require(hashlib.sha256(b64_bytes).hexdigest() == pr['xz_b64_sha256'], f'b64 sha256 mismatch for k4_clq{idx}')
        xz_bytes = u8.load_xz_or_b64(b64_path)
        require(len(xz_bytes) == pr['xz_bytes'], f'xz byte size mismatch for k4_clq{idx}')
        require(hashlib.sha256(xz_bytes).hexdigest() == pr['xz_sha256'], f'xz sha256 mismatch for k4_clq{idx}')
        stats['checked_xz_files'] += 1
        declared_steps += int(pr['lrat_add_steps'])
        if replay:
            raw = lzma.decompress(xz_bytes)
            require(len(raw) == pr['lrat_raw_bytes'], f'raw byte size mismatch for k4_clq{idx}')
            require(hashlib.sha256(raw).hexdigest() == pr['lrat_raw_sha256'], f'raw sha256 mismatch for k4_clq{idx}')
            clauses, nv = build_p4_t5461_cnf(cols16, expected_clq, core32)
            require(nv == pr['cnf_vars'] and len(clauses) == pr['cnf_clauses'], f'CNF size mismatch for k4_clq{idx}')
            replay_pure_rup_lrat(clauses, nv, raw, int(pr['lrat_add_steps']), stats)

    rem = d.get('remaining_open_clqs_by_k', {})
    require(list(rem.keys()) == ['5'] and len(rem['5']) == 2, 'Expected exactly 2 remaining open k=5 cliques (k5_clq0..1)')
    stats['declared_steps'] = declared_steps
    return {
        'status': 'ZAR14X20_W134_N8EQ3_P4_T5461_K4_4TO5_LRAT_VERIFIED_OK',
        't5461_repo_closure': '75/77',
        't5461_remaining_open': {'k5': 2, 'total': 2},
        'replayed': replay,
        'stats': dict(stats),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('manifest', nargs='?', default=str(HERE.parent / 'data' / 'zar14x20_w134_n8eq3_p4_t5461_k4_4to5_lrat_20261225.json'))
    ap.add_argument('--no-replay', action='store_true')
    args = ap.parse_args()
    res = verify_manifest(Path(args.manifest), replay=not args.no_replay)
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
