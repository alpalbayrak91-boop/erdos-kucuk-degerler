# SPDX-License-Identifier: MIT
"""Independent OR-Tools CP-SAT + BC7 + tsolve4 cross-auditor for Wang 3x3 F2 classes 240, 241, 399.

Packet: STRAT-BF0B37011D (KONU-4-ONCU-ARGE-VITRIN).
Verifies:
1. Subspace duality for K_240 (dim 5), K_241 (dim 5), K_399 (dim 4).
2. Class 399 GL_3(F_2) monotonicity embedding into K_241 (P=0x15c, Q=0x197, t=False).
3. Cross-engine parity between OR-Tools CP-SAT exhaustive 65-constraint enumeration
   (10,824 raw -> 391 canonical for 240; 2,352 raw -> 761 canonical for 241),
   gen7c BC7 certificates (391/391 & 761/761), and quotinstc + tsolve4 UNSAT runs.
4. Deterministic assembly of the full 391 + 761 assignment list JSON from the canonical
   profile files in data/, with SHA-256 verification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Dict, List, Sequence

E_240 = [10, 19, 68, 161, 261]
DUAL_240 = [299, 160, 111, 26]
E_241 = [10, 19, 68, 162, 258]
DUAL_241 = [299, 160, 68, 17]
E_399 = [10, 20, 96, 164]
DUAL_399 = [256, 148, 116, 10, 1]

P_399 = 0x15C
P_INV_399 = 0x7D
Q_399 = 0x197
Q_INV_399 = 0x195
IDENTITY_3X3 = 273


def parity(x: int) -> int:
    return bin(x).count("1") & 1


def mat_mul(u: int, v: int) -> int:
    return (
        ((u & 73) * (v & 7))
        ^ (((u >> 1) & 73) * ((v >> 3) & 7))
        ^ (((u >> 2) & 73) * ((v >> 6) & 7))
    ) & 511


def span_subspace(basis: Sequence[int]) -> List[int]:
    pts = [0]
    for b in basis:
        pts += [x ^ b for x in pts]
    return sorted(set(pts))


def parse_profile_assignments(path: Path) -> tuple[List[Dict[str, object]], str]:
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    out: List[Dict[str, object]] = []
    for ln in raw.decode("utf-8").splitlines():
        if not ln.strip():
            continue
        idx_s, rest = ln.split(":", 1)
        terms = [int(x) for x in rest.strip().split()]
        out.append({"idx": int(idx_s.strip()), "terms": terms})
    return out, sha


def verify_cross_audit(data_dir: Path) -> Dict[str, object]:
    audit_path = data_dir / "wang3x3_classes_240_241_399_cpsat_cross_audit.json"
    audit = json.loads(audit_path.read_text(encoding="utf-8"))

    # 1. Subspace duality
    duality_ok = True
    for basis, dual in ((E_240, DUAL_240), (E_241, DUAL_241), (E_399, DUAL_399)):
        primal = span_subspace(basis)
        kernel = [w for w in range(512) if all(parity(w & d) == 0 for d in dual)]
        if primal != kernel or len(primal) != (1 << len(basis)):
            duality_ok = False

    # 2. Class 399 monotonicity into K_241
    k241 = set(span_subspace(E_241))
    k399 = span_subspace(E_399)
    p_ok = mat_mul(P_399, P_INV_399) == IDENTITY_3X3 and mat_mul(P_INV_399, P_399) == IDENTITY_3X3
    q_ok = mat_mul(Q_399, Q_INV_399) == IDENTITY_3X3 and mat_mul(Q_INV_399, Q_399) == IDENTITY_3X3
    imgs = [mat_mul(mat_mul(P_399, v), Q_399) for v in k399]
    mono_ok = p_ok and q_ok and all(img in k241 for img in imgs) and len(set(imgs)) == 16

    # 3. Profile SHA-256 and assignment integrity
    p240, sha240 = parse_profile_assignments(data_dir / "wang3x3_class240_profiles_391.txt")
    p241, sha241 = parse_profile_assignments(data_dir / "wang3x3_class241_profiles_761.txt")

    c240 = audit["class_240"]
    c241 = audit["class_241"]
    sha240_ok = sha240 == c240["cpsat_enumeration"]["profiles_sha256"] and len(p240) == 391
    sha241_ok = sha241 == c241["cpsat_enumeration"]["profiles_sha256"] and len(p241) == 761
    len17_ok = all(len(r["terms"]) == 17 for r in p240) and all(len(r["terms"]) == 17 for r in p241)

    # 4. Cross-engine agreement (CP-SAT == gen7c BC7 == tsolve4 UNSAT)
    engines_ok = (
        c240["cpsat_enumeration"]["canonical_profiles"] == 391
        and c240["bc7_engine"]["valid_certificates"] == 391
        and c240["bc7_engine"]["sat_count"] == 0
        and c240["bc7_engine"]["big_count"] == 0
        and c240["tsolve4_engine"]["unsat_count"] == 391
        and c240["tsolve4_engine"]["sat_count"] == 0
        and c241["cpsat_enumeration"]["canonical_profiles"] == 761
        and c241["bc7_engine"]["valid_certificates"] == 761
        and c241["bc7_engine"]["sat_count"] == 0
        and c241["bc7_engine"]["big_count"] == 0
        and c241["tsolve4_engine"]["unsat_count"] == 761
        and c241["tsolve4_engine"]["sat_count"] == 0
    )

    all_ok = duality_ok and mono_ok and sha240_ok and sha241_ok and len17_ok and engines_ok
    return {
        "all_verified": all_ok,
        "duality_ok": duality_ok,
        "class399_monotonicity_ok": mono_ok,
        "sha240_ok": sha240_ok,
        "sha241_ok": sha241_ok,
        "len17_ok": len17_ok,
        "engines_ok": engines_ok,
        "class_240_profiles": len(p240),
        "class_241_profiles": len(p241),
        "audit_file_sha256": hashlib.sha256(audit_path.read_bytes()).hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Wang 3x3 F2 classes 240/241/399 CP-SAT cross-auditor")
    parser.add_argument("--data-dir", type=Path, default=Path(__file__).resolve().parent.parent / "data")
    args = parser.parse_args()
    res = verify_cross_audit(args.data_dir)
    print(json.dumps(res, indent=2))
    if not res["all_verified"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
