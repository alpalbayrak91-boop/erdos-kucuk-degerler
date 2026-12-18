# SPDX-License-Identifier: MIT
"""Standalone pure-stdlib independent verifier for STRAT-771F8478E7 (EYLEM-183436)
3-Vertex Simultaneous CP-SAT 60s Closure & 6-Branch Exact E(T) + e(T)=0 Certificates.

Model: Gemini 4 Carbon | Account: mulayimabi98 | Topic: KONU-4-ONCU-ARGE-VITRIN

Checks performed without relying on solver trust:
  1. Byte-level SHA-256 match against .sha256 sidecar and zero ASCII-36 currency symbols.
  2. Independent re-derivation of all 16 zero-remainder triples of v25_deg9_I10_20.
  3. Independent bitmask verification (symmetry, 0 triangles, max_deg <= 9, exact I_10,
     and exact graph SHA-256) on all 16 EYLEM-183436 40-vertex witness graphs and
     all 3 STRAT-F04365F0EB v6 repaired 40-vertex witness graphs.
  4. Cross-solver interval soundness (18s LB <= 60s/6-branch certified LB <= exact UB <= 18s UB).
  5. Static integrity check of formal/Ramsey3VertexRewireDecompositionSoundness.lean.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
from typing import Any, Dict, List, Sequence, Tuple

ERDOS_ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_WITNESS_JSON = (
    ERDOS_ROOT
    / "data"
    / "verified_witnesses"
    / "strat_771f8478e7_eylem183436_3vertex_60s_closure.json"
)
DEFAULT_SEED_JSON = (
    ERDOS_ROOT
    / "data"
    / "verified_witnesses"
    / "strat_a1b1d0aa25_ramsey_r3_10_v25_colab_live.json"
)
DEFAULT_LEAN_FILE = (
    ERDOS_ROOT / "formal" / "Ramsey3VertexRewireDecompositionSoundness.lean"
)

EXPECTED_DEG9_SHA = "64907c7ec99068c34a34b20869202e40a47f961c28e43be0807da6b061c9483c"
EXPECTED_UNRES_SHA = "85b3a983685bdff8e9b6f08d032168a09feacda834ce7c073e6a940559038a21"


def enumerate_ik_bitmask(
    adj_masks: Sequence[int], k: int, cutoff: int = 250000
) -> List[int]:
    if k == 0:
        return [0]
    n = len(adj_masks)
    if k > n:
        return []
    all_m = (1 << n) - 1
    na = [((all_m ^ int(adj_masks[i])) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    out: List[int] = []

    def dfs(cand: int, need: int, cur: int) -> None:
        if len(out) > cutoff or cand.bit_count() < need:
            return
        if need == 0:
            out.append(cur)
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1, cur | lsb)
            if len(out) > cutoff:
                return

    dfs(all_m, k, 0)
    return out


def audit_graph_40v(adj_masks: Sequence[int], max_deg_cap: int = 9) -> Dict[str, Any]:
    n = len(adj_masks)
    adj = [int(x) for x in adj_masks]
    sym_ok = (n == 40)
    for u in range(n):
        if adj[u] < 0 or adj[u] >= (1 << n) or ((adj[u] >> u) & 1):
            sym_ok = False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                sym_ok = False
    tri_3x = 0
    for u in range(n):
        bu = adj[u]
        for v in range(u + 1, n):
            if (bu >> v) & 1:
                tri_3x += (bu & adj[v]).bit_count()
    triangles = tri_3x // 3
    i10_sets = enumerate_ik_bitmask(adj, 10, cutoff=250000)
    degs = [x.bit_count() for x in adj]
    max_deg = max(degs) if degs else 0
    min_deg = min(degs) if degs else 0
    sha = hashlib.sha256(
        json.dumps(adj, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    valid = (
        sym_ok
        and len(i10_sets) <= 250000
        and triangles == 0
        and max_deg <= max_deg_cap
    )
    return {
        "valid": valid,
        "sym_ok": sym_ok,
        "n": n,
        "edges": sum(degs) // 2,
        "triangles": triangles,
        "min_deg": min_deg,
        "max_deg": max_deg,
        "exact_I10": len(i10_sets),
        "sha256": sha,
    }


def derive_16_zero_rem_triples_v5_order(
    deg9_masks: Sequence[int],
) -> List[List[int]]:
    i10 = enumerate_ik_bitmask(deg9_masks, 10, cutoff=500)
    n = len(deg9_masks)
    v_freq = [sum(1 for s in i10 if (s >> v) & 1) for v in range(n)]
    zero_triples: List[Tuple[int, Tuple[int, int, int]]] = []
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                m = (1 << u) | (1 << v) | (1 << w)
                if all((s & m) != 0 for s in i10):
                    zero_triples.append((-(v_freq[u] + v_freq[v] + v_freq[w]), (u, v, w)))
    zero_triples.sort()
    top16 = [t for _, t in zero_triples[:16]]
    ordered = [top16[idx] for sid in range(8) for idx in range(len(top16)) if idx % 8 == sid]
    return [[t[0], t[1], t[2]] for t in ordered]


def audit_lean_file_static(lean_path: pathlib.Path) -> Dict[str, Any]:
    if not lean_path.is_file():
        return {"ok": False, "reason": "LEAN_FILE_MISSING"}
    raw = lean_path.read_text(encoding="utf-8")
    if chr(36) in raw:
        return {"ok": False, "reason": "ASCII_36_IN_LEAN"}
    # Strip comments before scanning for forbidden proof tokens
    no_block = re.sub(r"/-.*?-\/", " ", raw, flags=re.DOTALL)
    code_only = re.sub(r"--[^\n]*", " ", no_block)
    has_sorry = bool(re.search(r"\b(sorry|admit|sorryAx)\b", code_only))
    has_axiom_decl = bool(re.search(r"^\s*axiom\s+", code_only, flags=re.MULTILINE))
    has_decide = bool(re.search(r"\b(decide|native_decide)\b", code_only))
    thm_count = len(re.findall(r"^\s*theorem\s+", code_only, flags=re.MULTILINE))
    ok = (not has_sorry) and (not has_axiom_decl) and (not has_decide) and thm_count >= 8
    return {
        "ok": ok,
        "theorem_count": thm_count,
        "has_sorry": has_sorry,
        "has_custom_axiom": has_axiom_decl,
        "has_decide": has_decide,
        "sha256": hashlib.sha256(raw.encode("utf-8")).hexdigest(),
    }


def verify_closure_package(
    witness_json_path: pathlib.Path = DEFAULT_WITNESS_JSON,
    seed_json_path: pathlib.Path = DEFAULT_SEED_JSON,
    lean_path: pathlib.Path = DEFAULT_LEAN_FILE,
) -> Dict[str, Any]:
    errors: List[str] = []
    if not witness_json_path.is_file():
        return {"ok": False, "errors": ["WITNESS_JSON_NOT_FOUND"]}
    sha_path = pathlib.Path(str(witness_json_path) + ".sha256")
    if not sha_path.is_file():
        return {"ok": False, "errors": ["WITNESS_SHA256_SIDECAR_NOT_FOUND"]}

    raw_bytes = witness_json_path.read_bytes()
    if chr(36).encode("utf-8") in raw_bytes:
        errors.append("KURAL3_ASCII36_FOUND_IN_WITNESS_JSON")
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    expected_sha = sha_path.read_text(encoding="utf-8").split()[0]
    if actual_sha != expected_sha:
        errors.append(f"SHA256_MISMATCH:{actual_sha}!={expected_sha}")

    doc = json.loads(raw_bytes.decode("utf-8"))
    if doc.get("package_code") != "STRAT-771F8478E7":
        errors.append(f"UNEXPECTED_PACKAGE:{doc.get('package_code')}")
    if int(doc.get("eylem_id", -1)) != 183436:
        errors.append(f"UNEXPECTED_EYLEM_ID:{doc.get('eylem_id')}")
    if float(doc.get("net_billed_usd", -1.0)) != 0.0:
        errors.append(f"NONZERO_NET_BILLED:{doc.get('net_billed_usd')}")

    seed_doc = json.loads(seed_json_path.read_text(encoding="utf-8"))
    deg9_masks = [int(x) for x in seed_doc["best_deg9_witness"]["adj_masks"]]
    unres_masks = [int(x) for x in seed_doc["best_unrestricted_witness"]["adj_masks"]]
    deg9_chk = audit_graph_40v(deg9_masks, max_deg_cap=9)
    unres_chk = audit_graph_40v(unres_masks, max_deg_cap=10)
    if (not deg9_chk["valid"]) or deg9_chk["sha256"] != EXPECTED_DEG9_SHA:
        errors.append("SEED_DEG9_VERIFICATION_FAILED")
    if (not unres_chk["valid"]) or unres_chk["sha256"] != EXPECTED_UNRES_SHA:
        errors.append("SEED_UNRES_VERIFICATION_FAILED")

    expected_triples = derive_16_zero_rem_triples_v5_order(deg9_masks)
    comp_16 = doc.get("eylem183436_16_triple_comparison", [])
    wit_16 = doc.get("verified_40v_witnesses_16", [])
    if len(comp_16) != 16 or len(wit_16) != 16:
        errors.append(f"EXPECTED_16_TRIPLES_GOT_{len(comp_16)}_{len(wit_16)}")

    verified_16_count = 0
    for idx in range(min(len(comp_16), len(wit_16), 16)):
        crow = comp_16[idx]
        wrow = wit_16[idx]
        if crow["triple"] != expected_triples[idx] or wrow["triple"] != expected_triples[idx]:
            errors.append(f"TRIPLE_ORDER_MISMATCH_AT_{idx}")
            continue
        g_audit = audit_graph_40v(wrow["adj_masks"], max_deg_cap=9)
        if not g_audit["valid"]:
            errors.append(f"INVALID_40V_WITNESS_AT_{idx}:{g_audit}")
            continue
        if g_audit["sha256"] != crow["verified_40v_witness_sha256"]:
            errors.append(f"WITNESS_SHA_MISMATCH_AT_{idx}")
            continue
        b18_lb = int(crow["baseline_18s"]["lb"])
        b18_ub = int(crow["baseline_18s"]["ub"])
        j_lb = int(crow["joint_certified"]["lb"])
        j_ub = int(crow["joint_certified"]["ub"])
        m_lb = int(crow["monolithic_60s"]["lb"])
        d_lb = int(crow["decomposed_6branch"]["lb"])
        if g_audit["exact_I10"] != j_ub:
            errors.append(
                f"EXACT_I10_MISMATCH_AT_{idx}:{g_audit['exact_I10']}!={j_ub}"
            )
            continue
        if not (0 <= b18_lb <= j_lb <= j_ub <= b18_ub):
            errors.append(
                f"INTERVAL_MONOTONICITY_VIOLATION_AT_{idx}:18s=[{b18_lb},{b18_ub}],joint=[{j_lb},{j_ub}]"
            )
            continue
        if m_lb > j_ub or d_lb > j_ub:
            errors.append(f"ENGINE_LB_EXCEEDS_UB_AT_{idx}")
            continue
        verified_16_count += 1

    v6_rows = doc.get("v6_remaining_3_triple_closure", [])
    raw_w3 = doc.get("raw_workloads", {}).get("workload_3_v6_open_3triples", [])
    if len(v6_rows) != 3 or len(raw_w3) != 3:
        errors.append(f"EXPECTED_3_V6_TRIPLES_GOT_{len(v6_rows)}_{len(raw_w3)}")
    verified_v6_count = 0
    for idx in range(min(len(v6_rows), len(raw_w3), 3)):
        vr = v6_rows[idx]
        rw = raw_w3[idx]
        g_audit = audit_graph_40v(rw["verified_witness_adj_masks"], max_deg_cap=9)
        if not g_audit["valid"]:
            errors.append(f"INVALID_V6_WITNESS_AT_{idx}:{g_audit}")
            continue
        j_lb = int(vr["joint_certified"]["lb"])
        j_ub = int(vr["joint_certified"]["ub"])
        b20_lb = int(vr["baseline_20s"]["lb"])
        b20_ub = int(vr["baseline_20s"]["ub"])
        if g_audit["exact_I10"] != j_ub or g_audit["sha256"] != vr["verified_40v_witness_sha256"]:
            errors.append(f"V6_EXACT_I10_OR_SHA_MISMATCH_AT_{idx}")
            continue
        if not (0 <= b20_lb <= j_lb <= j_ub <= b20_ub):
            errors.append(f"V6_INTERVAL_VIOLATION_AT_{idx}")
            continue
        verified_v6_count += 1

    lean_audit = audit_lean_file_static(lean_path)
    if not lean_audit["ok"]:
        errors.append(f"LEAN_STATIC_AUDIT_FAILED:{lean_audit}")

    return {
        "ok": len(errors) == 0,
        "package_code": doc.get("package_code"),
        "eylem_id": doc.get("eylem_id"),
        "model": doc.get("model"),
        "modal_run_id": doc.get("modal_run_id"),
        "witness_json_sha256": actual_sha,
        "verified_eylem183436_witnesses": verified_16_count,
        "verified_v6_repaired_witnesses": verified_v6_count,
        "lean_static_audit": lean_audit,
        "errors": errors,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Independent verifier for STRAT-771F8478E7 (EYLEM-183436)"
    )
    parser.add_argument("--witness-json", type=str, default=str(DEFAULT_WITNESS_JSON))
    args = parser.parse_args()
    res = verify_closure_package(witness_json_path=pathlib.Path(args.witness_json))
    out = json.dumps(res, indent=2, sort_keys=True)
    if chr(36) in out:
        raise RuntimeError("KURAL-3 violation in verifier output")
    print(out)
    if not res["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
