#!/usr/bin/env python3
"""Standalone verification suite for DALGA-E585-121917-mulayimabi (42 triple-verified witnesses).

Runs under both standard Python 3 and optimized `python3 -B -O -W error -m unittest`
using unittest assertions (no bare `assert` statements). Zero third-party dependencies
required for structural, roundtrip, triple-system, 4-core, obstruction, and pairwise
non-isomorphism verification; also runs tightened HiGHS spot checks when SciPy is installed.
"""
import collections
import hashlib
import pathlib
import unittest

LIVE_THRESHOLDS = {
    33: 133, 34: 138, 35: 143, 36: 148, 37: 154,
    38: 158, 39: 163, 40: 168, 41: 166, 42: 169,
    43: 172, 44: 178, 45: 183, 46: 186, 47: 190,
}

G6_FILENAME = "dalga_e585_121917_faruki985310_unpruned_cages_rekorlar.g6"


def dec_g6(s: str):
    if s.startswith(">>graph6<<"):
        s = s[10:]
    if not s:
        raise ValueError("Empty graph6 string")
    if ord(s[0]) == 126:
        if len(s) >= 2 and ord(s[1]) == 126:
            n = 0
            for c in s[2:8]:
                n = (n << 6) | (ord(c) - 63)
            payload = s[8:]
        else:
            n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63)
            payload = s[4:]
    else:
        if not (63 <= ord(s[0]) <= 125):
            raise ValueError(f"Invalid 6-bit graph6 header: {s!r}")
        n = ord(s[0]) - 63
        payload = s[1:]
    total_bits = n * (n - 1) // 2
    expected_chars = (total_bits + 5) // 6
    if len(payload) != expected_chars:
        raise ValueError(f"Length mismatch for n={n}: expected {expected_chars}, got {len(payload)}")
    bits = [(ord(c) - 63) >> (5 - k) & 1 for c in payload for k in range(6)]
    if any(bits[total_bits:]):
        raise ValueError(f"Non-zero trailing padding bits for n={n}")
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    return n, [p for p, b in zip(pairs, bits[:total_bits]) if b]


def enc_g6(n: int, edges) -> str:
    edge_set = {(min(u, v), max(u, v)) for u, v in edges if u != v}
    bits = [1 if (i, j) in edge_set else 0 for j in range(1, n) for i in range(j)]
    while len(bits) % 6 != 0:
        bits.append(0)
    if n <= 62:
        hdr = chr(n + 63)
    else:
        hdr = "~" + chr(((n >> 12) & 63) + 63) + chr(((n >> 6) & 63) + 63) + chr((n & 63) + 63)
    chars = [hdr]
    for idx in range(0, len(bits), 6):
        val = 0
        for k in range(6):
            val = (val << 1) | bits[idx + k]
        chars.append(chr(val + 63))
    return "".join(chars)


def wl6_hash(n: int, edges) -> str:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    colors = [str(len(adj[v])) for v in range(n)]
    for _ in range(6):
        new_c = []
        for v in range(n):
            sig = colors[v] + "|" + ",".join(sorted(colors[u] for u in adj[v]))
            new_c.append(hashlib.blake2b(sig.encode(), digest_size=8).hexdigest())
        colors = new_c
    return hashlib.blake2b(",".join(sorted(colors)).encode(), digest_size=8).hexdigest()


def decompose_triple_system(n: int, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    hubs = tuple(sorted(range(n), key=lambda v: -len(adj[v]))[:3])
    e_uu = sum(1 for i in range(3) for j in range(i + 1, 3) if hubs[j] in adj[hubs[i]])
    a_list = [v for v in range(n) if v not in hubs and all(u in adj[v] for u in hubs)]
    a_set = set(a_list)
    b_list = [v for v in range(n) if v not in hubs and v not in a_set]
    b_set = set(b_list)
    e_aa = sum(1 for u, v in edges if u in a_set and v in a_set)
    e_ub = sum(1 for u, v in edges if (u in hubs and v in b_set) or (v in hubs and u in b_set))
    w_hub = hubs[2]
    e_wb = sum(1 for b in b_list if b in adj[w_hub])
    e_bb = sum(1 for u, v in edges if u in b_set and v in b_set)
    deg_b_of_a = [sum(1 for w in adj[a] if w in b_set) for a in a_list]
    deg_b_in_b = [sum(1 for w in adj[b] if w in b_set) for b in b_list]
    deg_a_of_b = [sum(1 for w in adj[b] if w in a_set) for b in b_list]

    girth_b = 999
    for s in b_list:
        dist = {s: 0}
        par = {s: -1}
        q = collections.deque([s])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y not in b_set:
                    continue
                if y not in dist:
                    dist[y] = dist[x] + 1
                    par[y] = x
                    q.append(y)
                elif par[x] != y:
                    girth_b = min(girth_b, dist[x] + dist[y] + 1)

    vis = set()
    comps = []
    for s in b_list:
        if s not in vis:
            cv, ce = 0, 0
            q = collections.deque([s])
            vis.add(s)
            while q:
                x = q.popleft()
                cv += 1
                for y in adj[x]:
                    if y in b_set:
                        ce += 1
                        if y not in vis:
                            vis.add(y)
                            q.append(y)
            comps.append((cv, ce // 2))
    comps.sort()

    return {
        "hubs": hubs,
        "e_uu": e_uu,
        "e_aa": e_aa,
        "e_ub": e_ub,
        "e_wb": e_wb,
        "e_bb": e_bb,
        "a_list": a_list,
        "b_list": b_list,
        "adj": adj,
        "deg_b_of_a": deg_b_of_a,
        "deg_b_in_b": deg_b_in_b,
        "deg_a_of_b": deg_a_of_b,
        "girth_b": girth_b if girth_b < 999 else -1,
        "comps_b": comps,
    }


def peel_four_core(vertex_set, edges):
    alive = set(vertex_set)
    changed = True
    while changed:
        changed = False
        deg = {v: 0 for v in alive}
        for u, v in edges:
            if u in alive and v in alive:
                deg[u] += 1
                deg[v] += 1
        drop = [v for v, d in deg.items() if d < 4]
        if drop:
            for v in drop:
                alive.remove(v)
            changed = True
    return alive


def c19_canonical_triples(info):
    b_list = info["b_list"]
    b_set = set(b_list)
    adj = info["adj"]
    cyc = [b_list[0]]
    prev = -1
    while len(cyc) < len(b_list):
        cur = cyc[-1]
        nxt = [y for y in adj[cur] if y in b_set and y != prev][0]
        prev = cur
        cyc.append(nxt)
    pos = {v: i for i, v in enumerate(cyc)}
    m = len(cyc)
    triples = [tuple(sorted(pos[y] for y in adj[a] if y in b_set)) for a in info["a_list"]]
    best = None
    for sign in (1, -1):
        for shift in range(m):
            mapped = sorted(tuple(sorted(((sign * x + shift) % m) for x in t)) for t in triples)
            if best is None or mapped < best:
                best = mapped
    return tuple(best)


class TestDalgaE585UnprunedCages(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        here = pathlib.Path(__file__).resolve().parent
        g6_path = here / G6_FILENAME
        if not g6_path.exists():
            g6_path = pathlib.Path(G6_FILENAME)
        cls.here = here
        cls.g6_path = g6_path
        cls.rows = []
        with open(g6_path, encoding="utf-8") as f:
            for line in f:
                s = line.strip()
                if not s or s.startswith("#"):
                    continue
                parts = s.split()
                cls.rows.append((int(parts[0]), int(parts[1]), parts[2]))

    def test_01_count_roundtrip_and_thresholds(self):
        self.assertEqual(len(self.rows), 42)
        for n, m, g6 in self.rows:
            self.assertIn(n, LIVE_THRESHOLDS)
            self.assertGreater(m, LIVE_THRESHOLDS[n])
            rn, edges = dec_g6(g6)
            self.assertEqual(rn, n)
            self.assertEqual(len(edges), m)
            self.assertEqual(len(set(edges)), m)
            self.assertTrue(all(0 <= u < v < n for u, v in edges))
            self.assertEqual(enc_g6(rn, edges), g6)

    def test_02_triple_system_axioms_and_base_four_core_empty(self):
        unpruned_cubic = []
        genuine_34_g5 = []
        tc_girth8_kipI = set()

        for n, m, g6 in self.rows:
            _, edges = dec_g6(g6)
            info = decompose_triple_system(n, edges)
            self.assertEqual(info["e_aa"], 0)
            self.assertEqual(info["e_wb"], 0)
            self.assertEqual(info["e_ub"], 2 * len(info["b_list"]))
            self.assertIn(info["e_uu"], (1, 2))
            self.assertTrue(all(d == 3 for d in info["deg_b_of_a"]))
            self.assertEqual(
                m,
                6 * len(info["a_list"]) + 2 * len(info["b_list"]) + info["e_bb"] + info["e_uu"],
            )
            if info["e_uu"] == 2:
                self.assertLessEqual(max(info["deg_a_of_b"]), 2)
            else:
                self.assertLessEqual(max(info["deg_a_of_b"]), 3)
            self.assertEqual(len(peel_four_core(info["b_list"], edges)), 0)
            self.assertTrue(info["girth_b"] == -1 or info["girth_b"] >= 5)

            if min(info["deg_b_in_b"]) == 3 and max(info["deg_b_in_b"]) == 3:
                unpruned_cubic.append((n, m, len(info["b_list"]), info["e_bb"], info["girth_b"]))
            if min(info["deg_b_in_b"]) == 3 and max(info["deg_b_in_b"]) == 4 and info["girth_b"] == 5:
                self.assertLessEqual(info["e_bb"] + len(info["a_list"]) - 2 * len(info["b_list"]), 0)
                genuine_34_g5.append((n, m))
            if info["e_uu"] == 2 and info["girth_b"] == 8:
                tc_girth8_kipI.add(n)

        self.assertEqual(
            sorted(unpruned_cubic),
            [(45, 184, 28, 42, 7), (46, 190, 28, 42, 7), (47, 191, 30, 45, 8)],
        )
        self.assertEqual(sorted(genuine_34_g5), [(43, 173), (44, 179), (46, 188), (47, 192)])
        self.assertEqual(tc_girth8_kipI, {41, 42, 43, 44, 45, 46, 47})

    def test_03_pairwise_non_isomorphism_and_live_table_disjointness(self):
        buckets = collections.defaultdict(list)
        for n, m, g6 in self.rows:
            _, edges = dec_g6(g6)
            buckets[(n, m, wl6_hash(n, edges))].append((g6, edges))

        self.assertEqual(len(buckets), 40)
        multi = {k: v for k, v in buckets.items() if len(v) > 1}
        self.assertEqual(len(multi), 1)
        key_41_172 = next(iter(multi))
        self.assertEqual(key_41_172[:2], (41, 172))
        triple_41_172 = multi[key_41_172]
        self.assertEqual(len(triple_41_172), 3)

        c19_canons = set()
        comps_seen = []
        for _, edges in triple_41_172:
            info = decompose_triple_system(41, edges)
            comps_seen.append(tuple(info["comps_b"]))
            if info["comps_b"] == [(19, 19)]:
                c19_canons.add(c19_canonical_triples(info))
        self.assertEqual(sorted(comps_seen), [((5, 5), (5, 5), (9, 9)), ((19, 19),), ((19, 19),)])
        self.assertEqual(len(c19_canons), 2)

        tanik_path = self.here / "tanik_tablosu.txt"
        if tanik_path.exists():
            tanik_wl = set()
            with open(tanik_path, encoding="utf-8") as f:
                for line in f:
                    s = line.strip()
                    if not s or s.startswith("#"):
                        continue
                    parts = s.split()
                    if len(parts) >= 3 and parts[0].isdigit():
                        tn, tedges = dec_g6(parts[2])
                        tanik_wl.add((tn, len(tedges), wl6_hash(tn, tedges)))
            self.assertEqual(len(tanik_wl.intersection(buckets.keys())), 0)

    def test_04_obstruction_certificates_and_optional_scipy_spot_check(self):
        k44_edges = [(u, 4 + a) for u in range(4) for a in range(4)]
        self.assertEqual(len(peel_four_core(range(8), k44_edges)), 8)
        kipI_deg3_edges = [(u, 4 + a) for u in range(4) for a in range(3)] + [(0, 2), (1, 3)]
        deg_kipI = [0] * 7
        for u, v in kipI_deg3_edges:
            deg_kipI[u] += 1
            deg_kipI[v] += 1
        self.assertEqual(deg_kipI, [4] * 7)
        k34_2k2_edges = [(u, 3 + a) for u in range(3) for a in range(4)] + [(3, 4), (5, 6)]
        deg7 = [0] * 7
        for u, v in k34_2k2_edges:
            deg7[u] += 1
            deg7[v] += 1
        self.assertEqual(deg7, [4] * 7)

        try:
            import numpy as np
            from scipy.optimize import Bounds, LinearConstraint, milp
            from scipy.sparse import lil_matrix
        except ImportError:
            return

        def check_tight_highs(n, edges):
            m = len(edges)
            rows = n + 1 + 2 * m
            a = lil_matrix((rows, m + n))
            lo = np.zeros(rows)
            hi = np.zeros(rows)
            for k, (i, j) in enumerate(edges):
                a[i, k] = 1
                a[j, k] = 1
            for v in range(n):
                a[v, m + v] = -4
                a[n, m + v] = 1
            lo[n], hi[n] = 5, n
            r = n + 1
            for k, (i, j) in enumerate(edges):
                a[r, k] = 1
                a[r, m + i] = -1
                lo[r], hi[r] = -1, 0
                r += 1
                a[r, k] = 1
                a[r, m + j] = -1
                lo[r], hi[r] = -1, 0
                r += 1
            res = milp(
                c=np.zeros(m + n),
                constraints=LinearConstraint(a.tocsr(), lo, hi),
                integrality=np.ones(m + n),
                bounds=Bounds(0, 1),
            )
            return 0 if res.status == 2 else (1 if res.status == 0 else -1)

        self.assertEqual(check_tight_highs(*dec_g6("D~{")), 1)
        self.assertEqual(check_tight_highs(*dec_g6("D~w")), 0)
        trap_g6 = (
            "juvEMF@oMOw?oHo?y?MG@oAF??M?GMO?FA?@oC?M?A?w_?@o?@@oO??y?_?NcC??{C?_BgC?AFO?__FG_?"
            "ABcAC??waG??FAAA??[GAO??wGAA??wG?G_?[@G?G?F?H?G??w?AH??B_?CO_?F??AP???"
        )
        self.assertEqual(check_tight_highs(*dec_g6(trap_g6)), 1)
        tc_47_191 = [g6 for n, m, g6 in self.rows if (n, m) == (47, 191)][0]
        self.assertEqual(check_tight_highs(*dec_g6(tc_47_191)), 0)


if __name__ == "__main__":
    unittest.main()
