#!/usr/bin/env python3
"""
Independent COI=0 Referee Verifier for BLG-4D1AFFBA + FLEX-202612050620-0C476F:
  1. Compiles and runs an independent C++17 Floyd-Warshall + spanning-tree bridge engine
     across all 11,989,763 connected unlabeled graphs on n = 2..10 (A001349).
  2. Cross-verifies all 995 connected graphs for n = 2..7, all n = 10 extremal witnesses
     (min_ell(10) = 15), and the triangular graph family L(K_m) for m = 5..9 using
     NetworkX 3.6.1 (nx.all_pairs_shortest_path_length, nx.has_bridges, nx.is_isomorphic).
  3. Provides a unittest suite (--test) for reproducible machine verification.
"""

import json
import math
import os
import shutil
import subprocess
import sys
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations

import networkx as nx


EXPECTED_BY_N = {
    2: {"A001349": 1, "U_cc": 1, "N_cc": 0, "Z_ord": 0, "E_cc": 0, "min_ell": -1, "bridgeless_with_univ": 0},
    3: {"A001349": 2, "U_cc": 1, "N_cc": 1, "Z_ord": 0, "E_cc": 1, "min_ell": 3, "bridgeless_with_univ": 0},
    4: {"A001349": 6, "U_cc": 5, "N_cc": 1, "Z_ord": 0, "E_cc": 0, "min_ell": 6, "bridgeless_with_univ": 2},
    5: {"A001349": 21, "U_cc": 15, "N_cc": 6, "Z_ord": 2, "E_cc": 0, "min_ell": 6, "bridgeless_with_univ": 5},
    6: {"A001349": 112, "U_cc": 87, "N_cc": 25, "Z_ord": 11, "E_cc": 0, "min_ell": 9, "bridgeless_with_univ": 35},
    7: {"A001349": 853, "U_cc": 593, "N_cc": 260, "Z_ord": 147, "E_cc": 0, "min_ell": 9, "bridgeless_with_univ": 242},
    8: {"A001349": 11117, "U_cc": 6951, "N_cc": 4166, "Z_ord": 2807, "E_cc": 0, "min_ell": 12, "bridgeless_with_univ": 3237},
    9: {"A001349": 261080, "U_cc": 131525, "N_cc": 129555, "Z_ord": 100350, "E_cc": 0, "min_ell": 12, "bridgeless_with_univ": 67887},
    10: {"A001349": 11716571, "U_cc": 4348902, "N_cc": 7367669, "Z_ord": 6274829, "E_cc": 0, "min_ell": 15, "bridgeless_with_univ": 2436699},
}


def find_geng() -> str:
    for name in ("nauty-geng", "geng"):
        path = shutil.which(name)
        if path:
            return path
    raise RuntimeError("nauty-geng / geng not found in PATH")


def compile_cpp(cpp_path: str, bin_path: str) -> None:
    cmd = ["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", cpp_path, "-o", bin_path]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        raise RuntimeError(f"Compilation failed:\n{res.stderr}")


def run_chunk(geng: str, bin_path: str, n: int, res_mod: str | None = None) -> dict:
    geng_cmd = [geng, "-c", "-q", str(n)]
    if res_mod is not None:
        geng_cmd.append(res_mod)
    p1 = subprocess.Popen(geng_cmd, stdout=subprocess.PIPE)
    p2 = subprocess.Popen([bin_path, str(n)], stdin=p1.stdout, stdout=subprocess.PIPE, text=True)
    assert p1.stdout is not None
    p1.stdout.close()
    out, _ = p2.communicate()
    rc1 = p1.wait()
    if rc1 != 0 or p2.returncode != 0:
        raise RuntimeError(f"Worker failed for n={n} {res_mod}: geng={rc1}, bin={p2.returncode}")
    return json.loads(out.strip())


def merge_chunks(chunks: list[dict]) -> dict:
    base = dict(chunks[0])
    wits = list(base["min_ell_witnesses"])
    for c in chunks[1:]:
        for k in ("A001349", "U_cc", "N_cc", "Z_ord", "E_cc", "bridgeless_with_univ", "cc_viol", "br_nou"):
            base[k] += c[k]
        if c["min_ell"] != -1:
            if base["min_ell"] == -1 or c["min_ell"] < base["min_ell"]:
                base["min_ell"] = c["min_ell"]
                base["min_ell_count"] = c["min_ell_count"]
                wits = list(c["min_ell_witnesses"])
            elif c["min_ell"] == base["min_ell"]:
                base["min_ell_count"] += c["min_ell_count"]
                wits.extend(c["min_ell_witnesses"])
    base["min_ell_witnesses"] = sorted(set(wits))
    return base


def nx_chen_chvatal_metrics(G: nx.Graph) -> dict:
    nodes = list(G.nodes())
    n = len(nodes)
    dist = dict(nx.all_pairs_shortest_path_length(G))
    lines = set()
    has_univ = False
    for u, v in combinations(nodes, 2):
        duv = dist[u][v]
        L = frozenset(
            x for x in nodes
            if (dist[u][x] + dist[x][v] == duv
                or duv + dist[v][x] == dist[u][x]
                or dist[x][u] + duv == dist[x][v])
        )
        if len(L) == n:
            has_univ = True
        lines.add(L)
    ord_count = sum(1 for L in lines if len(L) == 2)
    sizes = sorted(len(L) for L in lines)
    return {
        "n": n,
        "m": G.number_of_edges(),
        "has_universal": has_univ,
        "ell": len(lines),
        "ord": ord_count,
        "has_bridge": nx.has_bridges(G),
        "line_sizes": sizes,
    }


def run_full_audit(max_n: int = 10, workers: int = 2) -> dict:
    here = os.path.dirname(os.path.abspath(__file__))
    cpp_path = os.path.join(here, "konu10_chen_chvatal_coi0_verifier_20261205.cpp")
    bin_path = os.path.join(here, "konu10_chen_chvatal_coi0_verifier_bin")
    geng = find_geng()

    t0 = time.time()
    compile_cpp(cpp_path, bin_path)

    cpp_results = {}
    for n in range(2, max_n + 1):
        tn = time.time()
        if n == 10 and workers > 1:
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futs = [ex.submit(run_chunk, geng, bin_path, n, f"{r}/{workers}") for r in range(workers)]
                res = merge_chunks([f.result() for f in futs])
        else:
            res = run_chunk(geng, bin_path, n)
        res["elapsed_s"] = round(time.time() - tn, 3)
        cpp_results[n] = res

    # NetworkX independent verification for all n=2..7 connected graphs (995 graphs)
    nx_summary = {}
    for n in range(2, 8):
        p = subprocess.run([geng, "-c", "-q", str(n)], capture_output=True, text=True, check=True)
        agg = {"A001349": 0, "U_cc": 0, "N_cc": 0, "Z_ord": 0, "E_cc": 0, "bridgeless_with_univ": 0, "min_ell": 10**9}
        for line in p.stdout.splitlines():
            if not line.strip():
                continue
            G = nx.from_graph6_bytes(line.strip().encode("ascii"))
            m = nx_chen_chvatal_metrics(G)
            agg["A001349"] += 1
            if not m["has_bridge"] and m["has_universal"]:
                agg["bridgeless_with_univ"] += 1
            if m["has_universal"]:
                agg["U_cc"] += 1
            else:
                agg["N_cc"] += 1
                if m["ell"] == n:
                    agg["E_cc"] += 1
                if m["ord"] == 0:
                    agg["Z_ord"] += 1
                if m["ell"] < agg["min_ell"]:
                    agg["min_ell"] = m["ell"]
        if agg["min_ell"] == 10**9:
            agg["min_ell"] = -1
        nx_summary[n] = agg

    # Inspect n=10 min_ell=15 witnesses via NetworkX
    wits_10_info = []
    petersen_comp = nx.complement(nx.petersen_graph())
    lk5 = nx.line_graph(nx.complete_graph(5))
    if 10 in cpp_results:
        for g6 in cpp_results[10]["min_ell_witnesses"]:
            G = nx.from_graph6_bytes(g6.encode("ascii"))
            m = nx_chen_chvatal_metrics(G)
            degs = sorted(dict(G.degree()).values())
            wits_10_info.append({
                "g6": g6,
                "m": m["m"],
                "degrees": degs,
                "ell": m["ell"],
                "has_universal": m["has_universal"],
                "ord": m["ord"],
                "unique_line_sizes": sorted(set(m["line_sizes"])),
                "iso_L_K5": nx.is_isomorphic(G, lk5),
                "iso_complement_Petersen": nx.is_isomorphic(G, petersen_comp),
                "is_complete_multipartite": nx.is_connected(nx.complement(G)) is False and all(
                    (len(c) <= 1 or nx.density(nx.complement(G).subgraph(c)) == 1.0)
                    for c in nx.connected_components(nx.complement(G))
                ),
            })

    # Verify L(K_m) for m = 5..9 via NetworkX
    lk_family = []
    for m_val in range(5, 10):
        G = nx.line_graph(nx.complete_graph(m_val))
        res = nx_chen_chvatal_metrics(G)
        formula = math.comb(m_val, 2) + math.comb(m_val, 4)
        lk_family.append({
            "m": m_val,
            "n": res["n"],
            "edges": res["m"],
            "ell": res["ell"],
            "formula_C_m_2_plus_C_m_4": formula,
            "matches_formula": res["ell"] == formula,
            "has_universal": res["has_universal"],
            "ord": res["ord"],
        })

    return {
        "total_elapsed_s": round(time.time() - t0, 3),
        "cpp_floyd_warshall": cpp_results,
        "nx_n2_n7": nx_summary,
        "n10_min_ell_witnesses": wits_10_info,
        "lk_m5_m9": lk_family,
    }


class TestChenChvatalCOI0(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.audit = run_full_audit(max_n=10, workers=2)

    def test_cpp_matches_expected_n2_to_n10(self) -> None:
        for n, exp in EXPECTED_BY_N.items():
            got = self.audit["cpp_floyd_warshall"][n]
            for k, v in exp.items():
                self.assertEqual(got[k], v, f"Mismatch at n={n}, key={k}: got {got[k]}, expected {v}")
            self.assertEqual(got["cc_viol"], 0, f"Chen-Chvatal violation at n={n}")
            self.assertEqual(got["br_nou"], 0, f"Bridge without universal line at n={n}")

    def test_nx_matches_cpp_n2_to_n7(self) -> None:
        for n in range(2, 8):
            for k in ("A001349", "U_cc", "N_cc", "Z_ord", "E_cc", "min_ell", "bridgeless_with_univ"):
                self.assertEqual(
                    self.audit["nx_n2_n7"][n][k],
                    self.audit["cpp_floyd_warshall"][n][k],
                    f"NX vs C++ mismatch at n={n}, key={k}",
                )

    def test_n10_extremal_witnesses_include_LK5(self) -> None:
        wits = self.audit["n10_min_ell_witnesses"]
        self.assertEqual(len(wits), 3)
        lk5_wits = [w for w in wits if w["iso_L_K5"] and w["iso_complement_Petersen"]]
        self.assertEqual(len(lk5_wits), 1)
        self.assertEqual(lk5_wits[0]["g6"], "IUZurzmmo")
        self.assertFalse(lk5_wits[0]["is_complete_multipartite"])
        self.assertEqual(lk5_wits[0]["unique_line_sizes"], [6])

    def test_lk_family_m5_to_m9(self) -> None:
        for row in self.audit["lk_m5_m9"]:
            self.assertTrue(row["matches_formula"], f"Formula mismatch for L(K_{row['m']})")
            self.assertFalse(row["has_universal"])
            self.assertEqual(row["ord"], 0)


if __name__ == "__main__":
    if "--test" in sys.argv:
        sys.argv.remove("--test")
        unittest.main()
    else:
        data = run_full_audit(max_n=10, workers=2)
        print(json.dumps(data, indent=2))
