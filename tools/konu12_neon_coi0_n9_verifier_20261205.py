#!/usr/bin/env python3
"""
KONU-12 FLEX-202612051040-27B63F: Independent Neon (COI=0, 2nd Referee) Verifier
Cross-checks our clean-room C++17 direct-backtracking engine (konu12_neon_coi0_n9_verifier_20261205.cpp)
against NetworkX VF2 (networkx.algorithms.isomorphism.GraphMatcher) on:
  1. ALL 1,251 unlabeled graphs for n=2..7.
  2. Full exact census on n=8 (12,346) and n=9 (274,668) with complement edge-count symmetry.
  3. ALL 36 pure Type-B-only graphs on n=9 (explicit VF2 bijections & 18 complementary pairs).
  4. ALL 2 gap-2 (d=1, tau=3, w=A) graphs on n=9 (explicit VF2 automorphisms & complement pair).
  5. Stratified sample of 200 graphs on n=9 (100% VF2 match vs C++17).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Verification role: Neon COI=0 2nd Referee (alchengtang7)
"""

import hashlib
import itertools
import json
import pathlib
import subprocess
import sys
import unittest
import networkx as nx
from networkx.algorithms import isomorphism

HERE = pathlib.Path(__file__).resolve().parent
CPP_SRC = HERE / "konu12_neon_coi0_n9_verifier_20261205.cpp"
CPP_BIN = HERE / "neon_coi0_asym_depth_n9_bin"


def compile_cpp():
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-o", str(CPP_BIN), str(CPP_SRC)],
        check=True,
    )


def run_cpp_for_n(n: int, extra_flag=None):
    p1 = subprocess.Popen(["nauty-geng", "-q", str(n)], stdout=subprocess.PIPE)
    cmd = [str(CPP_BIN), str(n)] + ([extra_flag] if extra_flag else [])
    p2 = subprocess.Popen(cmd, stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    p1.stdout.close()
    out, err = p2.communicate()
    p1.wait()
    if p1.returncode != 0 or p2.returncode != 0:
        raise RuntimeError(f"rc={p1.returncode},{p2.returncode} err={err}")
    return json.loads(out), err


def nx_from_g6(g6: str) -> nx.Graph:
    return nx.from_graph6_bytes(g6.strip().encode("ascii"))


def nx_tau(G: nx.Graph) -> int:
    nodes = list(G.nodes())
    best = len(nodes)
    for u, v in itertools.combinations(nodes, 2):
        nu = set(G.neighbors(u)) - {v}
        nv = set(G.neighbors(v)) - {u}
        c = len(nu ^ nv)
        if c < best:
            best = c
    return best


def nx_has_nontrivial_aut(G: nx.Graph):
    """Return a non-identity automorphism dict if |Aut(G)| > 1, else None."""
    gm = isomorphism.GraphMatcher(G, G)
    for mp in gm.isomorphisms_iter():
        if any(k != v for k, v in mp.items()):
            return mp
    return None


def nx_asymmetric_depth(G: nx.Graph):
    """Independent NetworkX VF2 implementation of (d(G), tau(G), witness_class)."""
    n = G.number_of_nodes()
    t = nx_tau(G)
    if nx_has_nontrivial_aut(G) is not None:
        return 0, t, "global"
    nodes = list(G.nodes())
    for r in range(1, t + 1):
        k = n - r
        cards = []
        found_a = False
        found_b = False
        for comb in itertools.combinations(nodes, k):
            sub = G.subgraph(comb)
            if not found_a and nx_has_nontrivial_aut(sub) is not None:
                found_a = True
            if not found_b:
                for prev in cards:
                    if isomorphism.GraphMatcher(sub, prev).is_isomorphic():
                        found_b = True
                        break
            cards.append(sub)
            if found_a and found_b:
                break
        if found_a or found_b:
            w = "AB" if (found_a and found_b) else ("A" if found_a else "B")
            return r, t, w
    return t, t, "A"


class TestNeonCOI0N9Verifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        compile_cpp()

    def test_01_cpp_vs_networkx_vf2_all_n2_to_n7(self):
        for n in range(2, 8):
            cpp_res, _ = run_cpp_for_n(n)
            g6_out = subprocess.check_output(["nauty-geng", "-q", str(n)], text=True)
            lines = [ln.strip() for ln in g6_out.splitlines() if ln.strip()]
            self.assertEqual(cpp_res["total"], len(lines))
            nx_d = {}
            nx_gap = 0
            nx_b = 0
            for g6 in lines:
                G = nx_from_g6(g6)
                d, tau, w = nx_asymmetric_depth(G)
                nx_d[str(d)] = nx_d.get(str(d), 0) + 1
                if d >= 1:
                    if d < tau:
                        nx_gap += 1
                    if w == "B":
                        nx_b += 1
            self.assertEqual(cpp_res["d_counts"], nx_d)
            self.assertEqual(cpp_res["asym_gap_d_lt_tau"], nx_gap)
            self.assertEqual(cpp_res["asym_b_only"], nx_b)
            self.assertTrue(cpp_res["complement_edge_symmetry_ok"])

    def test_02_n8_exact_census_and_symmetry(self):
        c8, _ = run_cpp_for_n(8)
        self.assertEqual(c8["total"], 12346)
        self.assertEqual(c8["asym"], 3696)
        self.assertEqual(c8["d_counts"], {"0": 8650, "1": 3688, "2": 8})
        self.assertEqual(c8["asym_gap_d_lt_tau"], 190)
        self.assertEqual(c8["asym_b_only"], 0)
        self.assertTrue(c8["complement_edge_symmetry_ok"])

    def test_03_n9_full_census_and_vf2_witness_certificates(self):
        c9, err_b = run_cpp_for_n(9, "--dump-b-only")
        self.assertEqual(c9["total"], 274668)
        self.assertEqual(c9["asym"], 135004)
        self.assertEqual(c9["d_counts"], {"0": 139664, "1": 132396, "2": 2608})
        self.assertEqual(c9["asym_gap_d_lt_tau"], 18682)
        self.assertEqual(c9["asym_b_only"], 36)
        self.assertEqual(c9["max_d"], 2)
        self.assertEqual(c9["asym_breakdown"]["d=1,tau=3,w=A"], 2)
        self.assertTrue(c9["complement_edge_symmetry_ok"])

        # Verify ALL 36 pure Type-B-only graphs independently via NetworkX VF2
        b_g6s = [ln.split()[2] for ln in err_b.strip().splitlines() if ln.startswith("B_ONLY")]
        self.assertEqual(len(b_g6s), 36)
        b_graphs = [nx_from_g6(s) for s in b_g6s]
        for G in b_graphs:
            self.assertEqual(nx_asymmetric_depth(G), (1, 2, "B"))
        # Verify 18 non-self-complementary complementary pairs via VF2
        paired = [False] * len(b_graphs)
        pair_count = 0
        for i, G in enumerate(b_graphs):
            if paired[i]:
                continue
            Gbar = nx.complement(G)
            self.assertFalse(isomorphism.GraphMatcher(G, Gbar).is_isomorphic())
            found_j = None
            for j in range(i + 1, len(b_graphs)):
                if not paired[j] and isomorphism.GraphMatcher(Gbar, b_graphs[j]).is_isomorphic():
                    found_j = j
                    break
            self.assertIsNotNone(found_j)
            paired[i] = paired[found_j] = True
            pair_count += 1
        self.assertEqual(pair_count, 18)

        # Verify ALL 2 gap-2 (d=1, tau=3, w=A) graphs independently via NetworkX VF2
        _, err_g2 = run_cpp_for_n(9, "--dump-gap2")
        g2_g6s = [ln.split()[1] for ln in err_g2.strip().splitlines() if ln.startswith("GAP2:")]
        self.assertEqual(len(g2_g6s), 2)
        G1, G2 = nx_from_g6(g2_g6s[0]), nx_from_g6(g2_g6s[1])
        self.assertEqual(nx_asymmetric_depth(G1), (1, 3, "A"))
        self.assertEqual(nx_asymmetric_depth(G2), (1, 3, "A"))
        self.assertTrue(isomorphism.GraphMatcher(G1, nx.complement(G2)).is_isomorphic())

    def test_04_n9_stratified_sample_vf2_agreement(self):
        # Sample every 1373rd graph from nauty-geng -q 9 (~200 graphs) and verify 100% VF2 match
        g6_out = subprocess.check_output(["nauty-geng", "-q", "9"], text=True)
        lines = [ln.strip() for ln in g6_out.splitlines() if ln.strip()]
        sample = lines[::1373]
        self.assertGreaterEqual(len(sample), 200)
        # Run C++17 on this exact sample
        proc = subprocess.run(
            [str(CPP_BIN), "9"],
            input="\n".join(sample) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        cpp_sample = json.loads(proc.stdout)
        nx_d = {}
        nx_gap = 0
        nx_b = 0
        for g6 in sample:
            d, tau, w = nx_asymmetric_depth(nx_from_g6(g6))
            nx_d[str(d)] = nx_d.get(str(d), 0) + 1
            if d >= 1:
                if d < tau:
                    nx_gap += 1
                if w == "B":
                    nx_b += 1
        self.assertEqual(cpp_sample["total"], len(sample))
        self.assertEqual(cpp_sample["d_counts"], nx_d)
        self.assertEqual(cpp_sample["asym_gap_d_lt_tau"], nx_gap)
        self.assertEqual(cpp_sample["asym_b_only"], nx_b)


if __name__ == "__main__":
    if "--test" in sys.argv:
        unittest.main(argv=[sys.argv[0]])
    else:
        compile_cpp()
        c9, err_g2 = run_cpp_for_n(9, "--dump-gap2")
        g2_g6s = [ln.split()[1] for ln in err_g2.strip().splitlines() if ln.startswith("GAP2:")]
        g2_certs = []
        for s in g2_g6s:
            G = nx_from_g6(s)
            certs = []
            for v in G.nodes():
                sub = G.subgraph([x for x in G.nodes() if x != v])
                aut = nx_has_nontrivial_aut(sub)
                if aut is not None:
                    certs.append({"deleted_vertex": v, "nontrivial_aut": aut})
            g2_certs.append({"g6": s, "m": G.number_of_edges(), "tau": nx_tau(G), "sym_cards": certs})
        print(json.dumps({"n9": c9, "gap2_vf2_certs": g2_certs}, indent=2))
