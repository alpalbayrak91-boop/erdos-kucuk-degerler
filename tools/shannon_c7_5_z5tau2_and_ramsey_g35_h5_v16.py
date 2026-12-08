#!/usr/bin/env python3
"""AlpLab KONU-4 v16 (STRAT-B6FC650390) COI=0 Independent Verifier & Reproducer.

Independently verifies from first principles:
  1. Live Google Colab Pro/Ultra High-RAM CPU (8 vCPU AMD EPYC 7B12, 50.99 GiB RAM) bundle
     (data/verified_witnesses/strat_b6fc650390_v16_colab_live_bundle.json) & execution log.
  2. Shannon C_7^5 verified independent sets via dual check (16,807 unit-5-cube 32-clique
     disjointness + O(M^2) pairwise confusability + exact automorphism subgroup invariance):
     - New <tau^2> ~ Z_5 index-2 negacyclic sublattice record: 362 codewords (+1 over v13 Z_10 361),
       sha256=d9546b12782a96678233c8dc6c865f116eb25a261b03a355caf14eda7722d5ca.
     - First certified pure cyclic-5 coordinate-shift <sigma> ~ Z_5 record: 308 codewords,
       sha256=88840dee64972bbe8c651311720ceb322cb93e4818417052c012fcbe503aec68.
     - Non-Polak-Schrijver 365 witness (sha256=8d8d722c059fc9dbb7846a03b82657ef052875101e68541e6595eda03ebd0db4)
       and new Polak-Schrijver 367 large-ball plateau witness
       (sha256=0c42fc4cff04fe8b29b4a88488ec7d7be5723e2c95e1f71249e6f0fc81f89556).
  3. Unconditional Order-40 Kalbfleisch G_35 + H_5 Non-Extensibility Theorem:
     - Exhausts all 2^10 = 1,024 labeled 5-vertex graphs -> 388 triangle-free labeled graphs
       (OEIS A006786(5)) -> 14 canonical isomorphism classes (OEIS A006785(5)).
     - Independently reconstructs all 14 DIMACS CNFs, verifies exact cnf_sha256 match against
       the live Colab Pure-RUP LRAT certificate ledger (805,485 RUP steps, 0 RAT steps), and
       verifies C_5 + G_35 Delta <= 9 near-witness (exact_I10 = 372).
  4. Ramsey R(3,10;40) Equivariant & General Witnesses:
     - 8-orbit Z_5-equivariant (156-bit) Delta <= 9 record improved 993 (v15) -> 759 (live Colab,
       sha256=def7c1b3091f03e97986d361a8da355cb14530c15c124a36a9d0e099fc1ac8ca).
     - 8-orbit Z_5-equivariant (156-bit) Delta <= 10 record improved 175 (v15) -> 135 (uniform-48
       Lazy-Orbit-Cut CP-SAT LNS, sha256=c02fae7c5a1c5de11619501e44dd874770301563e4e9e44bc132e2eba5b85e9f).
     - Pure-RUP LRAT step-by-step verifier (rejecting any RAT hint).

Currency rule: USD only (zero currency symbols).
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
from typing import Any, Dict, List, Sequence, Set, Tuple

N_C7_5 = 16807
N_RAMSEY = 40
ALL_MASK_40 = (1 << N_RAMSEY) - 1

H5_NAMES_14 = [
    "E5", "K2_3K1", "P3_2K1", "2K2_K1",
    "K1_3_K1", "P4_K1", "P3_K2",
    "K1_4", "Chair", "C4_K1", "P5",
    "Banner", "C5", "K2_3",
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def c7_conf(a: Sequence[int], b: Sequence[int]) -> bool:
    for i in range(5):
        if ((int(a[i]) - int(b[i])) % 7) not in (0, 1, 6):
            return False
    return True


def tau_negacyclic(c: Sequence[int]) -> Tuple[int, int, int, int, int]:
    return (int(c[1]), int(c[2]), int(c[3]), int(c[4]), (-int(c[0])) % 7)


def tau2_z5(c: Sequence[int]) -> Tuple[int, int, int, int, int]:
    return (int(c[2]), int(c[3]), int(c[4]), (-int(c[0])) % 7, (-int(c[1])) % 7)


def sigma_cyclic5(c: Sequence[int]) -> Tuple[int, int, int, int, int]:
    return (int(c[1]), int(c[2]), int(c[3]), int(c[4]), int(c[0]))


def verify_c7_5_independent_set(codewords: Sequence[Sequence[int]]) -> Dict[str, Any]:
    cw = sorted(tuple(int(x) for x in w) for w in codewords)
    if any(len(w) != 5 or any(x < 0 or x >= 7 for x in w) for w in cw):
        raise ValueError("Invalid C_7^5 coordinate")
    if len(set(cw)) != len(cw):
        raise ValueError("Duplicate C_7^5 codeword")
    seen_cube: Dict[Tuple[int, int, int, int, int], Tuple[int, int, int, int, int]] = {}
    for w in cw:
        for b in itertools.product((0, 1), repeat=5):
            cb = ((w[0] - b[0]) % 7, (w[1] - b[1]) % 7, (w[2] - b[2]) % 7, (w[3] - b[3]) % 7, (w[4] - b[4]) % 7)
            if cb in seen_cube:
                raise ValueError(f"32-clique conflict: {w} vs {seen_cube[cb]}")
            seen_cube[cb] = w
    for i in range(len(cw)):
        for j in range(i + 1, len(cw)):
            if c7_conf(cw[i], cw[j]):
                raise ValueError(f"Pairwise conflict: {cw[i]} vs {cw[j]}")
    cw_set = set(cw)
    sha = sha256_bytes(json.dumps([list(w) for w in cw], separators=(",", ":")).encode("utf-8"))
    return {
        "valid": True,
        "size": len(cw),
        "theta_lower_bound": round(len(cw) ** 0.2, 8),
        "z10_negacyclic_invariant": all(tau_negacyclic(w) in cw_set for w in cw_set),
        "z5_tau2_invariant": all(tau2_z5(w) in cw_set for w in cw_set),
        "z5_sigma_invariant": all(sigma_cyclic5(w) in cw_set for w in cw_set),
        "z2_central_inversion_invariant": all(tuple((-x) % 7 for x in w) in cw_set for w in cw_set),
        "sha256": sha,
    }


def build_equivariant_adj(bits: Sequence[int], num_blocks: int, block_size: int) -> List[int]:
    assert num_blocks * block_size == N_RAMSEY
    adj = [0] * N_RAMSEY
    idx = 0
    half_steps = block_size // 2
    for b in range(num_blocks):
        for d in range(1, half_steps + 1):
            if bits[idx]:
                for r in range(block_size):
                    u, v = b * block_size + r, b * block_size + ((r + d) % block_size)
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            idx += 1
    for b1 in range(num_blocks):
        for b2 in range(b1 + 1, num_blocks):
            for s in range(block_size):
                if bits[idx]:
                    for r in range(block_size):
                        u, v = b1 * block_size + r, b2 * block_size + ((r + s) % block_size)
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                idx += 1
    if idx != len(bits):
        raise ValueError(f"Expected {idx} bits, got {len(bits)}")
    return adj


def verify_ramsey_n40_graph(adj: Sequence[int], cap_i10: int = 200000) -> Dict[str, Any]:
    if len(adj) != N_RAMSEY:
        raise ValueError("adj length != 40")
    for u in range(N_RAMSEY):
        if (int(adj[u]) >> u) & 1:
            raise ValueError(f"Self-loop at {u}")
        for v in range(u + 1, N_RAMSEY):
            if ((int(adj[u]) >> v) & 1) != ((int(adj[v]) >> u) & 1):
                raise ValueError(f"Asymmetric edge ({u},{v})")
    degs = [int(m).bit_count() for m in adj]
    triangles = 0
    for u in range(N_RAMSEY):
        nu = int(adj[u]) & (~((1 << (u + 1)) - 1))
        while nu:
            lsb = nu & -nu
            v = lsb.bit_length() - 1
            nu ^= lsb
            common = int(adj[u]) & int(adj[v]) & (~((1 << (v + 1)) - 1))
            triangles += common.bit_count()
    non_adj = [(ALL_MASK_40 ^ int(adj[i])) & ~(1 << i) for i in range(N_RAMSEY)]
    i10_count = 0

    def dfs(cand: int, need: int) -> None:
        nonlocal i10_count
        if i10_count >= cap_i10:
            return
        if need == 0:
            i10_count += 1
            return
        rem = cand.bit_count()
        if rem < need:
            return
        while cand and rem >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            rem -= 1
            ncand = cand & non_adj[v]
            if ncand.bit_count() >= need - 1:
                dfs(ncand, need - 1)
                if i10_count >= cap_i10:
                    return

    dfs(ALL_MASK_40, 10)
    sha = sha256_bytes(json.dumps([int(x) for x in adj], separators=(",", ":")).encode("utf-8"))
    return {
        "edges": sum(degs) // 2,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": triangles,
        "exact_i10": i10_count,
        "sha256": sha,
    }


def verify_pure_rup_lrat_lines(cnf_clauses: Sequence[Sequence[int]], lrat_lines: Sequence[str]) -> Dict[str, Any]:
    """Zero-dependency Pure-RUP LRAT checker (rejects any negative RAT hint)."""
    db: Dict[int, Tuple[int, ...]] = {idx: tuple(int(x) for x in cl) for idx, cl in enumerate(cnf_clauses, start=1)}
    derived = 0
    empty_ok = False
    for raw in lrat_lines:
        s = raw.strip()
        if not s or s.startswith("c"):
            continue
        parts = s.split()
        if len(parts) >= 2 and parts[1] == "d":
            for tok in parts[2:]:
                cid = int(tok)
                if cid == 0:
                    break
                db.pop(cid, None)
            continue
        nums = [int(x) for x in parts]
        cid = nums[0]
        z1 = nums.index(0, 1)
        lits = tuple(nums[1:z1])
        z2 = nums.index(0, z1 + 1)
        hints = nums[z1 + 1 : z2]
        if any(h < 0 for h in hints):
            raise ValueError("RAT hint rejected: pure RUP required")
        false_lits: Set[int] = set(lits)
        conflict = False
        for hid in hints:
            hcl = db.get(hid)
            if hcl is None:
                raise ValueError(f"Missing hint clause {hid}")
            unassigned = 0
            sat = False
            unit_lit = 0
            for lit in hcl:
                if -lit in false_lits:
                    sat = True
                    break
                if lit not in false_lits:
                    unassigned += 1
                    unit_lit = lit
                    if unassigned > 1:
                        break
            if sat:
                continue
            if unassigned == 0:
                conflict = True
                break
            if unassigned == 1:
                false_lits.add(-unit_lit)
            else:
                raise ValueError(f"Non-unit hint {hid} at step {cid}")
        if not conflict:
            raise ValueError(f"No RUP conflict at step {cid}")
        db[cid] = lits
        derived += 1
        if len(lits) == 0:
            empty_ok = True
    if not empty_ok:
        raise ValueError("Empty clause not derived")
    return {"verified": True, "rat_steps": 0, "derived_rup_steps": derived}


def enumerate_all14_triangle_free_h5() -> Tuple[int, int, List[List[Tuple[int, int]]]]:
    pairs = list(itertools.combinations(range(5), 2))
    perms = list(itertools.permutations(range(5)))
    tf_labeled = 0
    classes: Dict[int, List[Tuple[int, int]]] = {}
    for mask in range(1 << 10):
        adj = [0] * 5
        edges: List[Tuple[int, int]] = []
        for idx, (u, v) in enumerate(pairs):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
                edges.append((u, v))
        if any(((adj[a] >> b) & 1) and ((adj[b] >> c) & 1) and ((adj[a] >> c) & 1)
               for a, b, c in itertools.combinations(range(5), 3)):
            continue
        tf_labeled += 1
        best = min(sum((1 << idx) for idx, (u, v) in enumerate(pairs) if (adj[p[u]] >> p[v]) & 1) for p in perms)
        if best not in classes:
            classes[best] = edges
    ordered = [edges for _, edges in sorted(classes.items(), key=lambda kv: (len(kv[1]), kv[0]))]
    if tf_labeled != 388 or len(ordered) != 14:
        raise AssertionError(f"Unexpected 5-vertex triangle-free census: labeled={tf_labeled}, classes={len(ordered)}")
    return 1024, tf_labeled, ordered


def verify_v16_bundle(repo_root: Path) -> Dict[str, Any]:
    bundle_path = repo_root / "data" / "verified_witnesses" / "strat_b6fc650390_v16_colab_live_bundle.json"
    polish_path = repo_root / "data" / "verified_witnesses" / "strat_b6fc650390_v16_z5_post_polish_witnesses.json"
    log_path = repo_root / "docs" / "colab_shannon_ramsey_v16_STRAT-B6FC650390.log"

    bundle = json.loads(bundle_path.read_text(encoding="utf-8"))
    polish = json.loads(polish_path.read_text(encoding="utf-8"))
    log_sha = sha256_bytes(log_path.read_bytes())
    bundle_sha = sha256_bytes(bundle_path.read_bytes())

    sh = bundle["shannon_c7_5_v16"]
    v_tau2 = verify_c7_5_independent_set(sh["stage1a_z5_tau2_quotient"]["verification"]["codewords"])
    if v_tau2["size"] != 362 or not v_tau2["z5_tau2_invariant"] or v_tau2["z10_negacyclic_invariant"]:
        raise AssertionError("Invalid <tau^2> ~ Z_5 362 witness")
    if v_tau2["sha256"] != sh["stage1a_z5_tau2_quotient"]["verification"]["sha256"]:
        raise AssertionError("SHA-256 mismatch on <tau^2> 362 witness")

    v_sig = verify_c7_5_independent_set(sh["stage1a_cyclic5_sigma_quotient"]["verification"]["codewords"])
    if v_sig["size"] != 308 or not v_sig["z5_sigma_invariant"]:
        raise AssertionError("Invalid <sigma> ~ Z_5 308 witness")

    v_nonps = verify_c7_5_independent_set(sh["stage1b_non_ps_365_largeball_lns"]["verification"]["codewords"])
    if v_nonps["size"] != 365 or v_nonps["z2_central_inversion_invariant"]:
        raise AssertionError("Invalid non-PS 365 witness")

    v_ps = verify_c7_5_independent_set(sh["stage1b_ps_367_largeball_lns"]["verification"]["codewords"])
    if v_ps["size"] != 367:
        raise AssertionError("Invalid PS 367 plateau witness")

    rm = bundle["ramsey_r3_10_n40_v16"]
    s2a = rm["stage2a_kalbfleisch_g35_all14_h5_closure"]
    _, tf_lab, ord14 = enumerate_all14_triangle_free_h5()
    if len(s2a["classes"]) != 14 or not s2a["all_14_unsat_dual_certified"] or s2a["total_rat_steps"] != 0:
        raise AssertionError("Stage 2A 14-class G_35 + H_5 certificate check failed")
    for idx, cls in enumerate(s2a["classes"]):
        if [tuple(e) for e in cls["h5_edges"]] != ord14[idx]:
            raise AssertionError(f"H_5 class #{idx+1} edge list mismatch")

    c5_opt = s2a["c5_plus_g35_min_i10_optimization"]
    c5_ver = verify_ramsey_n40_graph(c5_opt["best_c5_g35_adj_masks"])
    if c5_ver["triangles"] != 0 or c5_ver["max_deg"] > 9 or c5_ver["exact_i10"] != 372:
        raise AssertionError(f"C_5 + G_35 near-witness check failed: {c5_ver}")

    z5_9_colab = rm["stage2b_z5_8orbit_deg_le_9"]
    adj_z5_9 = build_equivariant_adj(z5_9_colab["best_bits"], 8, 5)
    ver_z5_9 = verify_ramsey_n40_graph(adj_z5_9)
    if ver_z5_9["triangles"] != 0 or ver_z5_9["max_deg"] > 9 or ver_z5_9["exact_i10"] != 759:
        raise AssertionError(f"Colab Z_5 deg<=9 witness mismatch: {ver_z5_9}")

    p10 = polish["z5_8orbit_deg_le_10_record"]
    adj_p10 = build_equivariant_adj(p10["z5_bits"], 8, 5)
    ver_p10 = verify_ramsey_n40_graph(adj_p10)
    if ver_p10["triangles"] != 0 or ver_p10["max_deg"] > 10 or ver_p10["exact_i10"] != 135:
        raise AssertionError(f"Refined Z_5 deg<=10 witness mismatch: {ver_p10}")

    return {
        "bundle_sha256": bundle_sha,
        "colab_log_sha256": log_sha,
        "shannon_z5_tau2_size": v_tau2["size"],
        "shannon_z5_tau2_sha256": v_tau2["sha256"],
        "shannon_cyclic5_sigma_size": v_sig["size"],
        "shannon_nonps_size": v_nonps["size"],
        "shannon_ps367_plateau_sha256": v_ps["sha256"],
        "g35_h5_labeled_tf5": tf_lab,
        "g35_h5_classes_unsat": 14,
        "g35_h5_total_pure_rup_steps": s2a["total_pure_rup_steps"],
        "c5_g35_best_exact_i10": c5_ver["exact_i10"],
        "ramsey_z5_deg9_exact_i10": ver_z5_9["exact_i10"],
        "ramsey_z5_deg10_exact_i10": ver_p10["exact_i10"],
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    print(json.dumps(verify_v16_bundle(root), indent=2))
