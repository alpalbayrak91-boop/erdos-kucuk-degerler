#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-trust witness, certificate-completeness, and dual-solver independent
UNSAT verifier for Erdos Problem #600 (r = 2, locally linear graphs, OEIS A400028).

Enforces strict epistemic scope separation between:
  1. ANALYTIC_U_EQUALITY: witness meets elementary closed-form U(n) = floor(n*floor((n+3)/2)/9).
  2. ANALYTIC_HIGMAN_GQ25_NONEXISTENCE: target T_ub+1 has zero feasible degree partitions.
  3. DUAL_INDEPENDENT_C11_UNSAT: target T_ub+1 proved UNSAT independently by TWO
     zero-shared-code C11 solvers (e600_ll_shard.c and e600_verify_cleanroom.c).
     Fails closed if DUAL_INDEPENDENT_C11_UNSAT is claimed for n >= 28 without a
     verified cleanroom shard certificate.
  4. SINGLE_SOLVER_SHARDED_UNSAT: target T_ub+1 covered across 100% of frontier
     residues by one solver (e600_ll_shard.c); explicitly distinguished from
     independent dual-solver recomputation.
  5. LITERATURE_OEIS_REV13_WITNESS_VERIFIED: lower-bound witness verified from
     scratch matching OEIS A400028 rev #13 (Manyama 2026-12-17); upper bound not
     recomputed in this repository.
"""
from __future__ import annotations

import argparse
import itertools
import json
import pathlib
import subprocess
import sys
import tempfile


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def u_bound(n: int) -> int:
    if n < 3:
        return 0
    return (n * ((n + 3) // 2)) // 9


def verify_witness(n: int, triples: list[list[int]]) -> None:
    edges: set[tuple[int, int]] = set()
    adj: list[set[int]] = [set() for _ in range(n)]
    deg = [0] * n
    for idx, t in enumerate(triples):
        require(isinstance(t, list) and len(t) == 3, f"n={n} triple[{idx}] bad shape")
        a, b, c = sorted(int(x) for x in t)
        require(0 <= a < b < c < n, f"n={n} triple[{idx}] out of range: {t}")
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1
        for u, v in ((a, b), (b, c), (a, c)):
            require((u, v) not in edges, f"n={n} duplicate edge {(u, v)}")
            edges.add((u, v))
            adj[u].add(v)
            adj[v].add(u)

    require(len(edges) == 3 * len(triples), f"n={n} edge count mismatch")
    for u, v in edges:
        common = adj[u] & adj[v]
        require(len(common) == 1, f"n={n} edge {(u, v)} in {len(common)} triangles != 1")

    found = []
    for a, b, c in itertools.combinations(range(n), 3):
        if b in adj[a] and c in adj[a] and c in adj[b]:
            found.append([a, b, c])
    norm = sorted(sorted(int(x) for x in t) for t in triples)
    require(found == norm, f"n={n} brute-force triangle mismatch: {len(found)} vs {len(norm)}")

    if triples:
        n_pos = sum(1 for d in deg if d > 0)
        s_max = (n_pos + 3) // 2
        for a, b, c in norm:
            require(deg[a] + deg[b] + deg[c] <= s_max, f"n={n} triple degree sum > {s_max}")


def verify_cleanroom_certificate(cert_path: pathlib.Path) -> set[str]:
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    verified_targets: set[str] = set()
    for key, ct in cert.get("targets", {}).items():
        require(ct["global_status"] == "UNSAT", f"cleanroom {key} not UNSAT")
        exp_mod = int(ct["shard_mod"])
        sh = ct["shards"]
        require(len(sh) == exp_mod, f"cleanroom {key} shard count {len(sh)} != {exp_mod}")
        require([int(s["shard_rem"]) for s in sh] == list(range(exp_mod)), f"cleanroom {key} missing residues")
        require(all(s["status"] == "UNSAT" for s in sh), f"cleanroom {key} non-UNSAT shard")
        require(
            all(s.get("solver") == "e600_verify_cleanroom_stateless_bitmask_v2" for s in sh),
            f"cleanroom {key} unexpected solver tag",
        )
        fnv_set = {str(s["frontier_fnv1a64"]) for s in sh}
        require(len(fnv_set) == 1, f"cleanroom {key} cross-shard frontier FNV-1a mismatch: {fnv_set}")
        front_set = {int(s["frontier_items"]) for s in sh}
        require(len(front_set) == 1, f"cleanroom {key} cross-shard frontier_items mismatch")
        exp_front = next(iter(front_set))
        require(sum(int(s["done_items"]) for s in sh) == exp_front, f"cleanroom {key} done_items != {exp_front}")
        require(sum(int(s["assigned_items"]) for s in sh) == exp_front, f"cleanroom {key} assigned != {exp_front}")
        # Verify per-partition frontier & node ledger consistency across all shards
        p_cnt = int(sh[0]["feasible_partitions"])
        for p_idx in range(p_cnt):
            pf_vals = {int(s["partition_ledger"][p_idx]["frontier"]) for s in sh}
            require(len(pf_vals) == 1, f"cleanroom {key} part {p_idx} frontier mismatch")
        part_front_sum = sum(int(sh[0]["partition_ledger"][p]["frontier"]) for p in range(p_cnt))
        require(part_front_sum == exp_front, f"cleanroom {key} partition frontier sum != {exp_front}")
        tot_nodes = sum(int(s["completed_nodes"]) for s in sh)
        part_node_sum = sum(
            int(s["partition_ledger"][p]["nodes"]) for s in sh for p in range(p_cnt)
        )
        require(part_node_sum == tot_nodes, f"cleanroom {key} partition node sum {part_node_sum} != {tot_nodes}")
        require(int(ct["total_completed_nodes"]) == tot_nodes, f"cleanroom {key} total node mismatch")
        verified_targets.add(key)
    return verified_targets


def verify_dataset(json_path: pathlib.Path) -> dict[str, int]:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    entries = data.get("entries", [])
    require(len(entries) == 36, f"expected 36 entries (n=0..35), got {len(entries)}")

    cleanroom_cert_path = json_path.parent / "certificates" / "cleanroom_dual_unsat_28_29_31_20261227.json"
    cleanroom_verified = (
        verify_cleanroom_certificate(cleanroom_cert_path)
        if cleanroom_cert_path.exists()
        else set()
    )
    primary_21_25_path = json_path.parent / "certificates" / "primary_dual_unsat_21_25_20270101.json"
    require(primary_21_25_path.exists(), "missing primary_dual_unsat_21_25_20270101.json")
    prim21_doc = json.loads(primary_21_25_path.read_text(encoding="utf-8"))
    primary_21_25_verified: set[str] = set()
    for key_p, exp_m, exp_f, exp_n in (
        ("n=21,T=26", 1, 1336, 29054448),
        ("n=22,T=28", 8, 601, 211162707),
        ("n=23,T=31", 1, 4204, 27100281),
        ("n=24,T=33", 8, 3461, 272546447),
        ("n=25,T=37", 8, 4323, 82768676),
    ):
        ctp = prim21_doc["targets"][key_p]
        require(ctp["global_status"] == "UNSAT", f"primary {key_p} not UNSAT")
        shp = ctp["shards"]
        require(len(shp) == exp_m, f"primary {key_p} shard count != {exp_m}")
        require([int(s["shard_rem"]) for s in shp] == list(range(exp_m)), f"primary {key_p} missing residues")
        require(all(s["status"] == "UNSAT" for s in shp), f"primary {key_p} non-UNSAT shard")
        require(sum(int(s["done_items"]) for s in shp) == exp_f, f"primary {key_p} frontier mismatch")
        require(sum(int(s["completed_nodes"]) for s in shp) == exp_n, f"primary {key_p} node mismatch")
        primary_21_25_verified.add(key_p)

    valid_tiers = {
        "ANALYTIC_U_EQUALITY",
        "ANALYTIC_HIGMAN_GQ25_NONEXISTENCE",
        "DUAL_INDEPENDENT_C11_UNSAT",
        "SINGLE_SOLVER_SHARDED_UNSAT",
        "LITERATURE_OEIS_REV13_WITNESS_VERIFIED",
        "EXACT_INTEGER_Z3_NR_COUPLED_UNSAT",
    }
    exact_count = 0
    dual_or_analytic_exact = 0
    prev_lb = 0
    for expected_n, row in enumerate(entries):
        n = int(row["n"])
        require(n == expected_n, f"index mismatch {n} != {expected_n}")
        un = u_bound(n)
        require(int(row["U_n"]) == un, f"n={n} U_n={row['U_n']} != {un}")
        t_lb = int(row["T_lb"])
        t_ub = int(row["T_ub"])
        require(0 <= t_lb <= t_ub <= un, f"n={n} invalid bounds [{t_lb}, {t_ub}] vs U={un}")
        require(t_lb >= prev_lb, f"n={n} T_lb={t_lb} decreased below {prev_lb}")
        prev_lb = t_lb

        witness = row["witness"]
        require(len(witness) == t_lb, f"n={n} witness len {len(witness)} != T_lb {t_lb}")
        verify_witness(n, witness)

        exp_elb = 0 if n < 3 else 3 * t_lb + 1
        exp_eub = 0 if n < 3 else 3 * t_ub + 1
        require(int(row["e_n_2_lb"]) == exp_elb, f"n={n} e_lb mismatch")
        require(int(row["e_n_2_ub"]) == exp_eub, f"n={n} e_ub mismatch")

        tier = row.get("upper_bound_verification_tier", "")
        require(tier in valid_tiers, f"n={n} missing/invalid upper_bound_verification_tier={tier!r}")
        if tier == "ANALYTIC_U_EQUALITY":
            require(t_ub == un, f"n={n} ANALYTIC_U_EQUALITY requires T_ub == U_n")
        if tier == "DUAL_INDEPENDENT_C11_UNSAT" and n >= 21:
            target_key = f"n={n},T={t_ub + 1}"
            require(
                target_key in cleanroom_verified,
                f"n={n} claims DUAL_INDEPENDENT_C11_UNSAT without verified cleanroom certificate for {target_key}",
            )
            if 21 <= n <= 25:
                require(
                    target_key in primary_21_25_verified,
                    f"n={n} claims DUAL_INDEPENDENT_C11_UNSAT without verified primary certificate for {target_key}",
                )

        is_exact = bool(row["exact"])
        require(is_exact == (t_lb == t_ub), f"n={n} exact flag mismatch")
        if is_exact:
            exact_count += 1
            if tier in ("ANALYTIC_U_EQUALITY", "ANALYTIC_HIGMAN_GQ25_NONEXISTENCE", "DUAL_INDEPENDENT_C11_UNSAT"):
                dual_or_analytic_exact += 1

    expected_exact = {
        0: 0, 1: 0, 2: 0, 3: 1, 4: 1, 5: 2, 6: 2, 7: 3, 8: 4, 9: 6,
        10: 6, 11: 7, 12: 9, 13: 10, 14: 12, 15: 15, 16: 15, 17: 17,
        18: 18, 19: 21, 20: 22, 21: 25, 22: 27, 23: 30, 24: 32, 25: 36,
        26: 40, 27: 45, 28: 45, 29: 47,
    }
    for n_k, t_k in expected_exact.items():
        row = entries[n_k]
        require(row["exact"] and row["T_lb"] == t_k and row["T_ub"] == t_k, f"n={n_k} exact value != {t_k}")

    oeis_rev13 = [
        0, 0, 0, 1, 1, 2, 2, 3, 4, 6, 6, 7, 9, 10, 12,
        15, 15, 17, 18, 21, 22, 25, 27, 30, 32, 36,
    ]
    for n_k, oeis_val in enumerate(oeis_rev13):
        row = entries[n_k]
        require(row.get("oeis_published_T") == oeis_val, f"n={n_k} oeis_published_T mismatch")
        require(row["T_lb"] == oeis_val, f"n={n_k} witness T_lb {row['T_lb']} != OEIS {oeis_val}")
        require(bool(row.get("provenance")), f"n={n_k} missing provenance")
    require(
        entries[26].get("oeis_published_T") is None and entries[27].get("oeis_published_T") is None,
        "n=26,27 must be marked post-rev13",
    )

    expected_post_bounds = {
        30: (48, 50), 31: (51, 55),
        32: (55, 59), 33: (60, 65), 34: (62, 68), 35: (67, 70),
    }
    for n_k, (lb_exp, ub_exp) in expected_post_bounds.items():
        row = entries[n_k]
        require(
            (row["T_lb"], row["T_ub"]) == (lb_exp, ub_exp),
            f"n={n_k} bounds {(row['T_lb'], row['T_ub'])} != {(lb_exp, ub_exp)}",
        )

    # Single-solver shard-completeness audit of Wave 1 (96 shards) and Wave 3a (31,57) (16 shards)
    cert1_path = json_path.parent / "certificates" / "wave1_gitlab_3250802981_full96_20261226.json"
    require(cert1_path.exists(), "missing wave1 full96 certificate file")
    cert1 = json.loads(cert1_path.read_text(encoding="utf-8"))
    for key, exp_mod, exp_front, exp_nodes in (
        ("n=28,T=46", 32, 277729, 16997838640),
        ("n=29,T=50", 16, 3717, 74022438),
        ("n=29,T=49", 24, 48239, 15859711480),
        ("n=30,T=52", 24, 1484, 20021444043),
    ):
        ct = cert1["targets"][key]
        require(ct["global_status"] == "UNSAT", f"{key} not UNSAT")
        sh = ct["shards"]
        require(len(sh) == exp_mod, f"{key} shard count != {exp_mod}")
        require([int(s["shard_rem"]) for s in sh] == list(range(exp_mod)), f"{key} missing residues")
        require(all(s["status"] == "UNSAT" for s in sh), f"{key} non-UNSAT shard")
        require(sum(int(s["done_items"]) for s in sh) == exp_front, f"{key} frontier coverage mismatch")
        require(sum(int(s["completed_nodes"]) for s in sh) == exp_nodes, f"{key} node sum mismatch")

    cert31_path = json_path.parent / "certificates" / "wave3a_n31_t57_gitlab_3250897092_full16_20261227.json"
    require(cert31_path.exists(), "missing wave3a (31,57) full16 certificate file")
    cert31 = json.loads(cert31_path.read_text(encoding="utf-8"))
    ct31 = cert31["targets"]["n=31,T=57"]
    sh31 = ct31["shards"]
    require(ct31["global_status"] == "UNSAT" and len(sh31) == 16, "(31,57) bad shard count")
    require([int(s["shard_rem"]) for s in sh31] == list(range(16)), "(31,57) missing residues")
    require(all(s["status"] == "UNSAT" for s in sh31), "(31,57) non-UNSAT shard")
    require(sum(int(s["done_items"]) for s in sh31) == 5196, "(31,57) frontier mismatch")
    require(sum(int(s["completed_nodes"]) for s in sh31) == 9161722469, "(31,57) node sum mismatch")

    cert29_path = json_path.parent / "certificates" / "wave2_n29_t48_gitlab_full48_20261227.json"
    require(cert29_path.exists(), "missing wave2 (29,48) full48 primary certificate file")
    cert29 = json.loads(cert29_path.read_text(encoding="utf-8"))
    ct29 = cert29["targets"]["n=29,T=48"]
    sh29 = ct29["shards"]
    require(ct29["global_status"] == "UNSAT" and len(sh29) == 48, "(29,48) bad shard count")
    require([int(s["shard_rem"]) for s in sh29] == list(range(48)), "(29,48) missing residues")
    require(all(s["status"] == "UNSAT" for s in sh29), "(29,48) non-UNSAT shard")
    require(sum(int(s["done_items"]) for s in sh29) == 98316, "(29,48) frontier mismatch")
    require(sum(int(s["completed_nodes"]) for s in sh29) == 1106336583884, "(29,48) node sum mismatch")
    require(
        "n=29,T=48" in cleanroom_verified and entries[29]["upper_bound_verification_tier"] == "DUAL_INDEPENDENT_C11_UNSAT",
        "n=29 must be DUAL_INDEPENDENT_C11_UNSAT with verified 64/64 cleanroom certificate",
    )
    require(
        exact_count == 30 and dual_or_analytic_exact == 30 and len(cleanroom_verified) == 8,
        f"unexpected exact/dual/cleanroom counters ({exact_count}, {dual_or_analytic_exact}, {len(cleanroom_verified)}); expected (30, 30, 8)",
    )
    z3_cert_path = json_path.parent / "certificates" / "nr_coupled_exact_z3_results_20270101.json"
    require(z3_cert_path.exists(), "missing nr_coupled_exact_z3_results_20270101.json")
    z3_doc = json.loads(z3_cert_path.read_text(encoding="utf-8"))
    require(int(z3_doc.get("real_witnesses_verified_zero_false_pruning", 0)) == 36, "z3 cert witness count != 36")
    for zk in ("n=30,T=51", "n=31,T=56", "n=35,T=73", "n=35,T=72", "n=35,T=71"):
        require(int(z3_doc["targets"][zk]["exact_z3_integer_survivors_count"]) == 0, f"z3 cert {zk} survivors != 0")
    so32 = z3_doc.get("second_order_z3_refinements", {}).get("n=32,T=59", {})
    require(int(so32.get("second_order_survivors_count", 0)) == 1, "z3 cert missing (32,59) unique survivor")

    return {
        "entries": len(entries),
        "exact_terms": exact_count,
        "dual_or_analytic_exact": dual_or_analytic_exact,
        "single_solver_exact": exact_count - dual_or_analytic_exact,
        "cleanroom_certs": len(cleanroom_verified),
    }


def verify_binaries(e600_dir: pathlib.Path) -> None:
    shard_bin = e600_dir / "e600_ll_shard"
    clean_bin = e600_dir / "e600_verify_cleanroom"
    with tempfile.TemporaryDirectory(prefix="e600_ver_") as td:
        tdir = pathlib.Path(td)
        if not shard_bin.exists():
            shard_bin = tdir / "e600_ll_shard"
            subprocess.run(
                ["gcc", "-O3", "-std=c11", "-fopenmp", "-Wall", "-Wextra", "-Werror",
                 str(e600_dir / "e600_ll_shard.c"), "-o", str(shard_bin)],
                check=True,
            )
        if not clean_bin.exists():
            clean_bin = tdir / "e600_verify_cleanroom"
            subprocess.run(
                ["gcc", "-O3", "-std=c11", "-fopenmp", "-Wall", "-Wextra", "-Werror",
                 str(e600_dir / "e600_verify_cleanroom.c"), "-o", str(clean_bin)],
                check=True,
            )

        # 1. Mandatory positive-SAT soundness canaries: ensure cleanroom verifier NEVER
        #    falsely declares UNSAT due to over-pruning on extremal locally linear graphs.
        sat_canaries = [(9, 6), (14, 12), (15, 15), (17, 17), (26, 40), (27, 45)]
        for n_s, t_s in sat_canaries:
            rs = subprocess.run(
                [str(clean_bin), str(n_s), str(t_s)],
                capture_output=True, text=True,
            )
            require(
                rs.returncode == 10 and "CLEANROOM_SAT " in rs.stdout,
                f"cleanroom positive-SAT soundness canary FAILED on ({n_s},{t_s}): rc={rs.returncode} out={rs.stdout}",
            )

        # 2. Cleanroom independent UNSAT regression suite
        unsat_targets = [
            (11, 8), (13, 11), (15, 16), (16, 16), (17, 18),
            (18, 19), (19, 22), (20, 24), (29, 51), (30, 53), (31, 58),
        ]
        r20 = subprocess.run([str(clean_bin), "20", "23", "1", "0", "4", "2"], capture_output=True, text=True, check=True)
        require("CLEANROOM_UNSAT " in r20.stdout, f"cleanroom failed on (20,23): {r20.stdout}")
        for n_u, t_u in unsat_targets:
            rc = subprocess.run(
                [str(clean_bin), str(n_u), str(t_u)],
                capture_output=True, text=True, check=True,
            )
            require("CLEANROOM_UNSAT " in rc.stdout, f"cleanroom failed on ({n_u},{t_u}): {rc.stdout}")

        for n_hi, t_hi in ((20, 23), (21, 28), (29, 51), (30, 53), (31, 58), (32, 60)):
            hj = tdir / f"hi_{n_hi}_{t_hi}.json"
            subprocess.run(
                [str(shard_bin), "--n", str(n_hi), "--target-t", str(t_hi),
                 "--split-depth", "5", "--threads", "4", "--json-out", str(hj)],
                check=True, stdout=subprocess.DEVNULL,
            )
            dh = json.loads(hj.read_text(encoding="utf-8"))
            require(dh["status"] == "UNSAT", f"shard_bin failed UNSAT on ({n_hi},{t_hi})")

        # 3. 4-way sharding node parity on (19, 22) for BOTH solvers + distinct-tree check
        full_j = tdir / "full.json"
        subprocess.run(
            [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "3",
             "--threads", "2", "--json-out", str(full_j)],
            check=True, stdout=subprocess.DEVNULL,
        )
        d_full = json.loads(full_j.read_text(encoding="utf-8"))
        require(d_full["status"] == "UNSAT", "expected UNSAT on (19,22)")
        sum_nodes = 0
        sum_items = 0
        for rem in range(4):
            sj = tdir / f"s_{rem}.json"
            subprocess.run(
                [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "3",
                 "--shard-mod", "4", "--shard-rem", str(rem), "--threads", "2", "--json-out", str(sj)],
                check=True, stdout=subprocess.DEVNULL,
            )
            ds = json.loads(sj.read_text(encoding="utf-8"))
            require(ds["status"] == "UNSAT", f"shard {rem} bad status")
            sum_nodes += int(ds["completed_nodes"])
            sum_items += int(ds["done_items"])
        require(sum_nodes == int(d_full["completed_nodes"]), "shard node parity mismatch")
        require(sum_items == int(d_full["done_items"]), "shard item count mismatch")

        cr_full_j = tdir / "cr_full.json"
        subprocess.run(
            [str(clean_bin), "19", "22", "1", "0", "3", "2", str(cr_full_j)],
            check=True, stdout=subprocess.DEVNULL,
        )
        d_cr_full = json.loads(cr_full_j.read_text(encoding="utf-8"))
        cr_sum_nodes = 0
        cr_sum_items = 0
        for rem in range(4):
            csj = tdir / f"cr_s_{rem}.json"
            subprocess.run(
                [str(clean_bin), "19", "22", "4", str(rem), "3", "2", str(csj)],
                check=True, stdout=subprocess.DEVNULL,
            )
            dcs = json.loads(csj.read_text(encoding="utf-8"))
            require(dcs["status"] == "UNSAT", f"cleanroom shard {rem} bad status")
            require(
                dcs["frontier_fnv1a64"] == d_cr_full["frontier_fnv1a64"],
                "cleanroom shard FNV-1a mismatch",
            )
            cr_sum_nodes += int(dcs["completed_nodes"])
            cr_sum_items += int(dcs["done_items"])
        require(cr_sum_nodes == int(d_cr_full["completed_nodes"]), "cleanroom shard node parity mismatch")
        require(cr_sum_items == int(d_cr_full["frontier_items"]), "cleanroom shard item count mismatch")
        require(
            cr_sum_nodes != sum_nodes,
            "cleanroom and primary solver had identical node counts on (19,22); expected distinct search tree",
        )

        # 4. Checkpoint/resume parity & SHA-256 tamper rejection on (19, 22)
        d4_j = tdir / "full_d4.json"
        subprocess.run(
            [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "4",
             "--threads", "1", "--json-out", str(d4_j)],
            check=True, stdout=subprocess.DEVNULL,
        )
        d_d4 = json.loads(d4_j.read_text(encoding="utf-8"))

        ckpt = tdir / "c.ckpt"
        p1_j = tdir / "p1.json"
        r1 = subprocess.run(
            [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "4",
             "--threads", "1", "--max-wall-sec", "0.02", "--ckpt-out", str(ckpt), "--json-out", str(p1_j)],
            capture_output=True, text=True,
        )
        raw = ckpt.read_bytes()
        bad_ckpt = tdir / "bad.ckpt"
        flipped = raw.replace(b"n=19", b"n=18", 1)
        bad_ckpt.write_bytes(flipped)
        r_bad = subprocess.run(
            [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "4",
             "--threads", "1", "--ckpt-in", str(bad_ckpt)],
            capture_output=True, text=True,
        )
        require(r_bad.returncode == 4, f"expected rc=4 on tampered ckpt, got {r_bad.returncode}")

        if r1.returncode == 75:
            p2_j = tdir / "p2.json"
            subprocess.run(
                [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "4",
                 "--threads", "2", "--ckpt-in", str(ckpt), "--ckpt-out", str(ckpt), "--json-out", str(p2_j)],
                check=True, stdout=subprocess.DEVNULL,
            )
            dp2 = json.loads(p2_j.read_text(encoding="utf-8"))
            require(int(dp2["completed_nodes"]) == int(d_d4["completed_nodes"]), "ckpt resume node mismatch")

        # 5. Adaptive sub-splitting + 3-way cross-runner sub-sharding node & partition parity
        ref_s0 = tdir / "ref_s0.json"
        subprocess.run(
            [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "2",
             "--shard-mod", "4", "--shard-rem", "0", "--threads", "1", "--json-out", str(ref_s0)],
            check=True, stdout=subprocess.DEVNULL,
        )
        d_ref_s0 = json.loads(ref_s0.read_text(encoding="utf-8"))
        ll_sub_nodes = 0
        ll_sub_done = 0
        ll_sub_fnvs: set[str] = set()
        ll_sub_tot = 0
        for sr in range(3):
            sj = tdir / f"ll_sub_{sr}.json"
            subprocess.run(
                [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "2",
                 "--shard-mod", "4", "--shard-rem", "0", "--subshard-mod", "3", "--subshard-rem", str(sr),
                 "--subsplit-min", "32", "--threads", "2", "--json-out", str(sj)],
                check=True, stdout=subprocess.DEVNULL,
            )
            ds = json.loads(sj.read_text(encoding="utf-8"))
            require(ds["status"] == "UNSAT", "ll subshard not UNSAT")
            ll_sub_nodes += int(ds["completed_nodes"])
            ll_sub_done += int(ds["subfrontier_done"])
            ll_sub_fnvs.add(str(ds["subfrontier_fnv1a64"]))
            ll_sub_tot = int(ds["subfrontier_total"])
        require(len(ll_sub_fnvs) == 1 and ll_sub_done == ll_sub_tot, "ll subshard FNV/done mismatch")
        require(ll_sub_nodes == int(d_ref_s0["completed_nodes"]), "ll subshard node parity mismatch")

        cref_s0 = tdir / "cref_s0.json"
        subprocess.run([str(clean_bin), "19", "22", "4", "0", "2", "1", str(cref_s0)], check=True, stdout=subprocess.DEVNULL)
        dc_ref_s0 = json.loads(cref_s0.read_text(encoding="utf-8"))
        cr_ck = tdir / "cr_sub.ckpt"
        cr_p1 = tdir / "cr_p1.json"
        subprocess.run([str(clean_bin), "19", "22", "4", "0", "2", "1", str(cr_p1), "0.0001", str(cr_ck)], stdout=subprocess.DEVNULL)
        cr_sub_nodes = 0
        cr_sub_done = 0
        cr_sub_fnvs: set[str] = set()
        cr_sub_tot = 0
        cr_parts = [0] * int(dc_ref_s0["feasible_partitions"])
        for sr in range(3):
            csj = tdir / f"cr_sub_{sr}.json"
            subprocess.run(
                [str(clean_bin), "19", "22", "4", "0", "2", "2", str(csj), "60", str(cr_ck), "3", str(sr)],
                check=True, stdout=subprocess.DEVNULL,
            )
            dcs = json.loads(csj.read_text(encoding="utf-8"))
            require(dcs["status"] == "UNSAT", "cr subshard not UNSAT")
            cr_sub_nodes += int(dcs["completed_nodes"])
            cr_sub_done += int(dcs["subfrontier_done"])
            cr_sub_fnvs.add(str(dcs["subfrontier_fnv1a64"]))
            cr_sub_tot = int(dcs["subfrontier_total"])
            for p_i in range(len(cr_parts)):
                cr_parts[p_i] += int(dcs["partition_ledger"][p_i]["nodes"])
        require(len(cr_sub_fnvs) == 1 and cr_sub_done == cr_sub_tot, "cr subshard FNV/done mismatch")
        require(cr_sub_nodes == int(dc_ref_s0["completed_nodes"]), "cr subshard node parity mismatch")
        require(cr_parts == [int(p["nodes"]) for p in dc_ref_s0["partition_ledger"]], "cr subshard partition ledger mismatch")

        # 6. Z3-survivors filter soundness, invalid-spec rejection (rc=2), and ckpt filter binding (rc=4)
        z3_bad = subprocess.run(
            [str(shard_bin), "--n", "19", "--target-t", "22", "--z3-survivors", "5^6,4^9"],
            capture_output=True, text=True,
        )
        require(z3_bad.returncode == 2, f"expected rc=2 on malformed --z3-survivors, got {z3_bad.returncode}")

        z3_sum_bad = subprocess.run(
            [str(shard_bin), "--n", "19", "--target-t", "22", "--z3-survivors", "4:16"],
            capture_output=True, text=True,
        )
        require(z3_sum_bad.returncode == 2, f"expected rc=2 on wrong-3T --z3-survivors, got {z3_sum_bad.returncode}")

        z3_j = tdir / "z3_19_22.json"
        z3_ck = tdir / "z3_19_22.ckpt"
        rz3 = subprocess.run(
            [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "4",
             "--threads", "1", "--z3-survivors", "4:15,3:2", "--max-wall-sec", "0.0001",
             "--ckpt-out", str(z3_ck), "--json-out", str(z3_j)],
            capture_output=True, text=True,
        )
        if z3_ck.is_file():
            r_mismatch = subprocess.run(
                [str(shard_bin), "--n", "19", "--target-t", "22", "--split-depth", "4",
                 "--threads", "1", "--ckpt-in", str(z3_ck)],
                capture_output=True, text=True,
            )
            require(r_mismatch.returncode == 4, f"expected rc=4 on missing --z3-survivors resume, got {r_mismatch.returncode}")
        _ = rz3




def verify_package_manifest_integrity(e600_dir: pathlib.Path) -> int:
    """Fails closed if any manifest SHA-256/byte record or SHA256SUMS.txt entry drifts."""
    import hashlib

    checked_manifests = 0
    for man_path in sorted(e600_dir.glob("A400028_oeis_update_manifest_*.json")):
        man = json.loads(man_path.read_text(encoding="utf-8"))
        for nk, layer in man.get("epistemic_layers", {}).items():
            for sk in ("primary_solver", "cleanroom_solver"):
                if sk in layer:
                    s = layer[sk]
                    for fkey, hkey in (("file", "sha256"), ("certificate", "certificate_sha256")):
                        rel = str(s[fkey]).removeprefix("e600/")
                        fp = e600_dir / rel
                        require(fp.is_file(), f"manifest missing {rel}")
                        got = hashlib.sha256(fp.read_bytes()).hexdigest()
                        require(
                            got == s[hkey],
                            f"manifest hash mismatch epistemic_layers[{nk}].{sk}.{hkey}: {s[hkey]} != {got}",
                        )
        for sec in ("package_files", "sealed_repository_blobs"):
            for k, meta in man.get(sec, {}).items():
                rel = str(k).removeprefix("e600/")
                fp = e600_dir / rel
                require(fp.is_file(), f"manifest {sec} missing {rel}")
                raw = fp.read_bytes()
                got_sha = hashlib.sha256(raw).hexdigest()
                require(len(raw) == int(meta["bytes"]), f"manifest {sec}[{k}] byte size mismatch")
                require(got_sha == str(meta["sha256"]), f"manifest {sec}[{k}] sha256 mismatch")
        checked_manifests += 1

    sums_path = e600_dir / "SHA256SUMS.txt"
    if sums_path.is_file():
        for ln in sums_path.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            exp_sha, rel = ln.strip().split(None, 1)
            fp = e600_dir / rel.strip()
            require(fp.is_file(), f"SHA256SUMS missing {rel}")
            got_sha = hashlib.sha256(fp.read_bytes()).hexdigest()
            require(got_sha == exp_sha, f"SHA256SUMS mismatch on {rel}: {exp_sha} != {got_sha}")

    for p in sorted(list(e600_dir.iterdir()) + list((e600_dir / "certificates").glob("*.json"))):
        if p.is_file() and p.suffix in (".py", ".c", ".seq", ".txt", ".md", ".json"):
            txt = p.read_text(encoding="utf-8")
            require(chr(36) not in txt, f"Forbidden currency byte 36 in {p.name}")
    return checked_manifests


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent verifier for Erdos #600 (r=2, OEIS A400028)")
    ap.add_argument("--with-binaries", action="store_true", help="Also run C11 cleanroom SAT/UNSAT + shard/ckpt parity")
    args = ap.parse_args()

    here = pathlib.Path(__file__).resolve().parent
    stats = verify_dataset(here / "a400028_exact_and_witnesses_20261226.json")
    verify_package_manifest_integrity(here)
    if args.with_binaries:
        verify_binaries(here)
    print(
        f"VERIFY_E600_OK entries={stats['entries']} exact_terms={stats['exact_terms']} "
        f"dual_or_analytic_exact={stats['dual_or_analytic_exact']} "
        f"single_solver_exact={stats['single_solver_exact']} "
        f"cleanroom_certs={stats['cleanroom_certs']} "
        f"binaries_checked={1 if args.with_binaries else 0}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
