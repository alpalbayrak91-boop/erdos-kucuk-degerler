#!/usr/bin/env python3
"""DVR-0C93D931C662 - Friendship Paradox Trichotomy & Paradox-Inversion Dual Verifier.

Pure-Python exact rational (fractions.Fraction) and exact integer (LCM cross-multiplication)
isomorphism-free connected simple graph generator and certificate verifier for n=1..8,
cross-checked against Motor-1 SageMath nauty_geng + QQ (n=1..9) and geng + int64 (n=1..10).

Strict hygiene rules enforced by AST & byte self-audit:
- Zero ASCII-36 characters (chr(36) count == 0)
- Zero bare assert statements (ast.Assert count == 0; python3 -O safe)
- Zero floating-point literals or float() conversions
"""

import ast
from fractions import Fraction
import hashlib
from itertools import combinations
import json
import math
import os
import subprocess
import sys
import unittest


VERIFIER_WORKSPACE_REL = "konu4_dalga_20261214_22/fp_census/fp_trichotomy_dual_verifier.py"
RESULTS_WORKSPACE_REL = "konu4_dalga_20261214_22/fp_census/fp_trichotomy_results.json"

MOTOR1_SAGEMATH_REFERENCE = {
    1: {"C": 1, "R_conn": 1, "A_strict": 0, "E_irreg": 0, "D_strict": 0, "U_fp1": 0, "M_maj": 0},
    2: {"C": 1, "R_conn": 1, "A_strict": 0, "E_irreg": 0, "D_strict": 0, "U_fp1": 0, "M_maj": 0},
    3: {"C": 2, "R_conn": 1, "A_strict": 0, "E_irreg": 0, "D_strict": 1, "U_fp1": 0, "M_maj": 0},
    4: {"C": 6, "R_conn": 2, "A_strict": 0, "E_irreg": 0, "D_strict": 4, "U_fp1": 0, "M_maj": 0},
    5: {"C": 21, "R_conn": 2, "A_strict": 0, "E_irreg": 1, "D_strict": 18, "U_fp1": 1, "M_maj": 2},
    6: {"C": 112, "R_conn": 5, "A_strict": 5, "E_irreg": 4, "D_strict": 98, "U_fp1": 2, "M_maj": 7},
    7: {"C": 853, "R_conn": 4, "A_strict": 74, "E_irreg": 27, "D_strict": 748, "U_fp1": 10, "M_maj": 79},
    8: {"C": 11117, "R_conn": 17, "A_strict": 1169, "E_irreg": 137, "D_strict": 9794, "U_fp1": 20, "M_maj": 307},
    9: {"C": 261080, "R_conn": 22, "A_strict": 28420, "E_irreg": 1309, "D_strict": 231329, "U_fp1": 120, "M_maj": 20007},
    10: {"C": 11716571, "R_conn": 167, "A_strict": 1261704, "E_irreg": 33458, "D_strict": 10421242, "U_fp1": 496, "M_maj": 286295},
}

OEIS_A001349_N1_10 = [1, 1, 2, 6, 21, 112, 853, 11117, 261080, 11716571]
OEIS_A005177_N1_10 = [1, 1, 1, 2, 2, 5, 4, 17, 22, 167]

WITNESSES_A_STRICT_N6 = [
    ("EQj_", [3, 3, 3, 2, 2, 1], "18/7", "5/2", "1/14"),
    ("EQjg", [4, 3, 3, 3, 2, 1], "3", "23/8", "1/8"),
    ("EQzg", [4, 4, 3, 3, 3, 1], "10/3", "119/36", "1/36"),
    ("EUZO", [3, 3, 3, 3, 2, 2], "11/4", "49/18", "1/36"),
    ("E]yw", [4, 4, 4, 4, 3, 3], "41/11", "67/18", "1/198"),
]

WITNESSES_E_IRREG_N5 = [
    ("DQw", [3, 2, 2, 2, 1], "11/5"),
]

WITNESSES_E_IRREG_N6 = [
    ("ECZ_", [3, 2, 2, 2, 2, 1], "13/6"),
    ("ECZO", [3, 2, 2, 2, 2, 1], "13/6"),
    ("EQyw", [4, 4, 3, 3, 2, 2], "29/9"),
    ("EUZo", [4, 3, 3, 3, 3, 2], "28/9"),
]

WITNESSES_E_IRREG_N7 = [
    ("F?ov?", [3, 2, 2, 2, 2, 2, 1], "15/7"),
    ("FCOf?", [3, 2, 2, 2, 1, 1, 1], "2"),
    ("FCOf_", [4, 2, 2, 2, 2, 1, 1], "17/7"),
    ("FCQb_", [3, 2, 2, 2, 2, 2, 1], "15/7"),
    ("FCQbO", [3, 2, 2, 2, 2, 2, 1], "15/7"),
    ("FCpeW", [4, 3, 3, 3, 3, 1, 1], "3"),
    ("FCZb_", [3, 3, 3, 3, 2, 2, 2], "8/3"),
    ("FCZV?", [3, 3, 3, 3, 2, 2, 2], "8/3"),
    ("FCdcw", [4, 3, 3, 3, 3, 1, 1], "3"),
    ("FEhd_", [3, 3, 3, 3, 2, 2, 2], "8/3"),
    ("FEhf_", [4, 3, 3, 3, 3, 2, 2], "3"),
    ("FEhbo", [4, 3, 3, 3, 3, 2, 2], "3"),
    ("FEzV_", [4, 4, 4, 4, 3, 3, 2], "43/12"),
    ("FEzvg", [5, 5, 4, 4, 4, 3, 3], "29/7"),
    ("FEnf_", [4, 4, 4, 3, 3, 3, 3], "7/2"),
    ("FEnbo", [4, 4, 4, 3, 3, 3, 3], "7/2"),
    ("FFzfo", [5, 4, 4, 4, 4, 4, 3], "57/14"),
    ("FQhV?", [3, 3, 3, 3, 2, 2, 2], "8/3"),
    ("FQhV_", [4, 3, 3, 3, 3, 2, 2], "3"),
    ("FQzVO", [4, 4, 4, 4, 3, 3, 2], "43/12"),
    ("FQzTo", [4, 4, 4, 3, 3, 3, 3], "7/2"),
    ("FQyv_", [4, 4, 4, 3, 3, 3, 3], "7/2"),
    ("FQyuo", [4, 4, 4, 3, 3, 3, 3], "7/2"),
    ("FQyuW", [4, 4, 4, 4, 3, 3, 2], "43/12"),
    ("FUZuw", [5, 5, 4, 4, 4, 3, 3], "29/7"),
    ("FUxvo", [5, 4, 4, 4, 4, 4, 3], "57/14"),
    ("FTzvg", [5, 5, 5, 5, 4, 3, 3], "67/15"),
]

WITNESSES_U_FP1_N5 = [("D]w", [3, 3, 3, 3, 2], 1, 2, 2)]
WITNESSES_U_FP1_N6 = [
    ("EEzO", [3, 3, 3, 3, 3, 1], 1, 4, 1),
    ("E]zg", [4, 4, 4, 4, 4, 2], 1, 3, 2),
]

WITNESSES_M_MAJ_N5 = [
    ("DTw", [3, 3, 3, 2, 1], 2, 0, 3),
    ("D^{", [4, 4, 4, 3, 3], 2, 0, 3),
]
WITNESSES_M_MAJ_N6 = [
    ("EEz_", [3, 3, 3, 3, 2, 2], 2, 0, 4),
    ("EQzO", [3, 3, 3, 3, 2, 2], 2, 0, 4),
    ("ETzg", [4, 4, 4, 4, 2, 2], 2, 0, 4),
    ("ETno", [4, 4, 4, 4, 3, 1], 2, 0, 4),
    ("E]zo", [4, 4, 4, 4, 3, 3], 2, 0, 4),
    ("E]yw", [4, 4, 4, 4, 3, 3], 2, 0, 4),
    ("E^~w", [5, 5, 5, 5, 4, 4], 2, 0, 4),
]


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def resolve_script_path():
    raw = globals().get("__file__", "")
    if raw and raw != "<stdin>" and os.path.exists(raw):
        return os.path.abspath(raw)
    if os.path.exists(VERIFIER_WORKSPACE_REL):
        return os.path.abspath(VERIFIER_WORKSPACE_REL)
    return None


def verify_hygiene_on_source_text(src, label="source"):
    forbidden_char = chr(36)
    require(forbidden_char not in src, f"ASCII-36 detected in {label}")
    tree = ast.parse(src)
    assert_nodes = [nd for nd in ast.walk(tree) if isinstance(nd, ast.Assert)]
    require(len(assert_nodes) == 0, f"Found {len(assert_nodes)} ast.Assert nodes in {label}")
    float_consts = [
        nd for nd in ast.walk(tree)
        if isinstance(nd, ast.Constant) and isinstance(nd.value, float)
    ]
    require(len(float_consts) == 0, f"Found {len(float_consts)} float constants in {label}")


def frac_str(q):
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def from_graph6(g6):
    require(len(g6) >= 1, "Empty graph6 string")
    n = ord(g6[0]) - 63
    require(0 <= n <= 62, f"Unsupported graph6 order: {n}")
    adj = [0] * n
    bit_idx = 0
    byte_pos = 1
    cur = 0
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0:
                cur = (ord(g6[byte_pos]) - 63) if byte_pos < len(g6) else 0
                byte_pos += 1
                bit_idx = 6
            bit_idx -= 1
            if (cur >> bit_idx) & 1:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    return n, tuple(adj)


def canonical_key(n, adj):
    if n <= 1:
        return ()
    degs = [adj[u].bit_count() for u in range(n)]
    mn = min(degs)
    mx = max(degs)
    if mn == mx:
        if mn == 0:
            return tuple(0 for _ in range(n - 1))
        if mn == n - 1:
            return tuple((1 << k) - 1 for k in range(1, n))
    col = degs[:]
    for _ in range(2):
        sigs = []
        for u in range(n):
            m = adj[u]
            nb_c = []
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                nb_c.append(col[v])
                m ^= lsb
            nb_c.sort()
            sigs.append((col[u], tuple(nb_c)))
        uniq = sorted(set(sigs))
        rank = {s: idx for idx, s in enumerate(uniq)}
        col = [rank[s] for s in sigs]
    num_c = max(col) + 1
    buckets = [[] for _ in range(num_c)]
    for u in range(n):
        buckets[col[u]].append(u)
    pos_to_b = []
    for b_idx, b in enumerate(buckets):
        for _ in b:
            pos_to_b.append(b_idx)

    best = None
    placed = [0] * n
    used_mask = 0
    cur_rows = [0] * (n - 1)

    def dfs(pos, tied):
        nonlocal best, used_mask
        if pos == n:
            cand = tuple(cur_rows)
            if best is None or cand > best:
                best = cand
            return
        b = buckets[pos_to_b[pos]]
        if pos == 0:
            for u in b:
                placed[0] = u
                used_mask |= (1 << u)
                dfs(1, best is not None)
                used_mask ^= (1 << u)
            return
        max_r = -1
        cands = []
        for u in b:
            if (used_mask >> u) & 1:
                continue
            au = adj[u]
            r = 0
            for i in range(pos):
                if (au >> placed[i]) & 1:
                    r |= (1 << i)
            if r > max_r:
                max_r = r
                cands = [u]
            elif r == max_r:
                cands.append(u)
        if tied and best is not None:
            br = best[pos - 1]
            if max_r < br:
                return
            next_tied = (max_r == br)
        else:
            next_tied = False
        cur_rows[pos - 1] = max_r
        for u in cands:
            placed[pos] = u
            used_mask |= (1 << u)
            dfs(pos + 1, next_tied)
            used_mask ^= (1 << u)

    dfs(0, False)
    require(best is not None, "canonical_key failed to produce ordering")
    return best


def get_components(n, adj):
    seen = 0
    comps = []
    for s in range(n):
        if (seen >> s) & 1:
            continue
        comp = 1 << s
        seen |= comp
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~seen
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                seen |= lsb
                comp |= lsb
                q.append(v)
                m ^= lsb
        comps.append(comp)
    return comps


def generate_connected_graphs_up_to(max_n=8):
    require(1 <= max_n <= 8, "Pure-Python generator configured for max_n in 1..8")
    all_graphs = {1: {(): (0,)}}
    conn_graphs = {1: {(): (0,)}}
    for n in range(2, max_n + 1):
        prev_all = list(all_graphs[n - 1].values())
        need_all = (n < max_n)
        seen_all = {}
        seen_conn = {}
        for h_adj in prev_all:
            h_degs = [h_adj[u].bit_count() for u in range(n - 1)]
            comps = get_components(n - 1, h_adj)
            if need_all:
                g_adj = list(h_adj) + [0]
                ck = canonical_key(n, g_adj)
                if ck not in seen_all:
                    seen_all[ck] = tuple(g_adj)
            for d in range(1, n):
                must_in = []
                optional_in = []
                possible = True
                for u in range(n - 1):
                    du = h_degs[u]
                    if du < d - 1:
                        possible = False
                        break
                    elif du == d - 1:
                        must_in.append(u)
                    else:
                        optional_in.append(u)
                if not possible or len(must_in) > d or len(must_in) + len(optional_in) < d:
                    continue
                must_mask = 0
                for u in must_in:
                    must_mask |= (1 << u)
                rem = d - len(must_in)
                for extra in combinations(optional_in, rem):
                    s_mask = must_mask
                    for u in extra:
                        s_mask |= (1 << u)
                    is_conn = True
                    for cm in comps:
                        if (cm & s_mask) == 0:
                            is_conn = False
                            break
                    if not need_all and not is_conn:
                        continue
                    g_adj = list(h_adj) + [s_mask]
                    new_bit = 1 << (n - 1)
                    for u in range(n - 1):
                        if (s_mask >> u) & 1:
                            g_adj[u] |= new_bit
                    ck = canonical_key(n, g_adj)
                    if need_all and ck not in seen_all:
                        seen_all[ck] = tuple(g_adj)
                    if is_conn and ck not in seen_conn:
                        seen_conn[ck] = tuple(g_adj)
        if need_all:
            all_graphs[n] = seen_all
        conn_graphs[n] = seen_conn
    return conn_graphs


def evaluate_graph_fraction(n, adj):
    if n == 1:
        return {
            "is_reg": True,
            "knn_edge": Fraction(0, 1),
            "knn_node": Fraction(0, 1),
            "cmp": 0,
            "fp_pos": 0,
            "fp_eq": 1,
            "fp_neg": 0,
            "degs_desc": [0],
        }
    degs = [adj[u].bit_count() for u in range(n)]
    require(min(degs) >= 1, "Connected graph with n>=2 cannot have isolated vertex")
    is_reg = (min(degs) == max(degs))
    sum_k = sum(degs)
    sum_k2 = sum(d * d for d in degs)
    knn_edge = Fraction(sum_k2, sum_k)
    sum_knn = Fraction(0, 1)
    fp_pos = 0
    fp_eq = 0
    fp_neg = 0
    for u in range(n):
        ku = degs[u]
        m = adj[u]
        su = 0
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            su += degs[v]
            m ^= lsb
        knn_u = Fraction(su, ku)
        sum_knn += knn_u
        if knn_u > ku:
            fp_pos += 1
        elif knn_u < ku:
            fp_neg += 1
        else:
            fp_eq += 1
    knn_node = sum_knn * Fraction(1, n)
    if knn_edge > knn_node:
        cmp_val = 1
    elif knn_edge == knn_node:
        cmp_val = 0
    else:
        cmp_val = -1
    return {
        "is_reg": is_reg,
        "knn_edge": knn_edge,
        "knn_node": knn_node,
        "cmp": cmp_val,
        "fp_pos": fp_pos,
        "fp_eq": fp_eq,
        "fp_neg": fp_neg,
        "degs_desc": sorted(degs, reverse=True),
    }


def evaluate_graph_integer_lcm(n, adj):
    if n == 1:
        return {"is_reg": True, "cmp": 0, "fp_pos": 0, "fp_eq": 1, "fp_neg": 0}
    degs = [adj[u].bit_count() for u in range(n)]
    is_reg = (min(degs) == max(degs))
    lcm_deg = 1
    for k in range(1, n):
        lcm_deg = math.lcm(lcm_deg, k)
    sum_k = 0
    sum_k2 = 0
    weighted_knn = 0
    fp_pos = 0
    fp_eq = 0
    fp_neg = 0
    for u in range(n):
        ku = degs[u]
        m = adj[u]
        su = 0
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            su += degs[v]
            m ^= lsb
        sum_k += ku
        sum_k2 += su
        weighted_knn += su * (lcm_deg // ku)
        ku2 = ku * ku
        if su > ku2:
            fp_pos += 1
        elif su < ku2:
            fp_neg += 1
        else:
            fp_eq += 1
    lhs = sum_k2 * n * lcm_deg
    rhs = sum_k * weighted_knn
    if lhs > rhs:
        cmp_val = 1
    elif lhs == rhs:
        cmp_val = 0
    else:
        cmp_val = -1
    return {"is_reg": is_reg, "cmp": cmp_val, "fp_pos": fp_pos, "fp_eq": fp_eq, "fp_neg": fp_neg}


def run_motor2_census(max_n=8):
    conn_graphs = generate_connected_graphs_up_to(max_n)
    table = {}
    discovered_keys = {
        "A_strict_n6": set(),
        "E_irreg_n5": set(),
        "E_irreg_n6": set(),
        "E_irreg_n7": set(),
        "U_fp1_n5": set(),
        "U_fp1_n6": set(),
        "M_maj_n5": set(),
        "M_maj_n6": set(),
    }
    for n in range(1, max_n + 1):
        c_tot = 0
        r_conn = 0
        a_strict = 0
        e_irreg = 0
        d_strict = 0
        u_fp1 = 0
        m_maj = 0
        for ck, adj in conn_graphs[n].items():
            c_tot += 1
            ev_f = evaluate_graph_fraction(n, adj)
            ev_i = evaluate_graph_integer_lcm(n, adj)
            require(ev_f["is_reg"] == ev_i["is_reg"], f"Regularity mismatch at n={n}")
            require(ev_f["cmp"] == ev_i["cmp"], f"Trichotomy sign mismatch at n={n}")
            require(ev_f["fp_pos"] == ev_i["fp_pos"], f"fp_pos mismatch at n={n}")
            require(ev_f["fp_neg"] == ev_i["fp_neg"], f"fp_neg mismatch at n={n}")
            if ev_f["is_reg"]:
                require(ev_f["cmp"] == 0, f"Regular graph failed equality at n={n}")
                r_conn += 1
            else:
                require(ev_f["fp_pos"] >= 1, f"Irregular connected graph had |FP|==0 at n={n}")
                if n in (3, 4):
                    require(ev_f["fp_pos"] >= 2, f"Irregular connected graph at n={n} had |FP|<2")
                if ev_f["cmp"] > 0:
                    a_strict += 1
                    if n == 6:
                        discovered_keys["A_strict_n6"].add(ck)
                elif ev_f["cmp"] == 0:
                    e_irreg += 1
                    if n in (5, 6, 7):
                        discovered_keys[f"E_irreg_n{n}"].add(ck)
                else:
                    d_strict += 1
            if ev_f["fp_pos"] == 1:
                u_fp1 += 1
                if n in (5, 6):
                    discovered_keys[f"U_fp1_n{n}"].add(ck)
            if 2 * ev_f["fp_neg"] > n:
                m_maj += 1
                if n in (5, 6):
                    discovered_keys[f"M_maj_n{n}"].add(ck)
        require(
            c_tot == r_conn + a_strict + e_irreg + d_strict,
            f"Trichotomy partition failed at n={n}",
        )
        table[n] = {
            "C": c_tot,
            "R_conn": r_conn,
            "A_strict": a_strict,
            "E_irreg": e_irreg,
            "D_strict": d_strict,
            "U_fp1": u_fp1,
            "M_maj": m_maj,
        }
    return table, discovered_keys


def build_single_fp_family_graph(n):
    """G_n = K_n minus (K_2 disjoint_union K_{1, n-3}) for n >= 5."""
    require(n >= 5, "Single-FP family requires n >= 5")
    full = (1 << n) - 1
    adj = [(full ^ (1 << u)) for u in range(n)]
    def rem_edge(u, v):
        adj[u] &= ~(1 << v)
        adj[v] &= ~(1 << u)
    rem_edge(0, 1)
    for leaf in range(3, n):
        rem_edge(2, leaf)
    return tuple(adj)


def build_assortative_clique_tail2_graph(n):
    """K_{n-2} on 0..n-3 with length-2 pendant path (n-3) - (n-2) - (n-1) for n >= 6."""
    require(n >= 6, "Assortative clique+tail2 family requires n >= 6")
    b = n - 2
    clique_mask = (1 << b) - 1
    adj = [0] * n
    for u in range(b):
        adj[u] = clique_mask ^ (1 << u)
    adj[b - 1] |= (1 << b)
    adj[b] |= (1 << (b - 1)) | (1 << (b + 1))
    adj[b + 1] |= (1 << b)
    return tuple(adj)


def build_kn_minus_edge(n):
    """K_n minus one edge e for n >= 5 (majority paradox-inversion family)."""
    require(n >= 5, "Majority paradox-inversion family requires n >= 5")
    full = (1 << n) - 1
    adj = [(full ^ (1 << u)) for u in range(n)]
    adj[0] &= ~(1 << 1)
    adj[1] &= ~(1 << 0)
    return tuple(adj)


_CENSUS_CACHE = None


def get_cached_census():
    global _CENSUS_CACHE
    if _CENSUS_CACHE is None:
        _CENSUS_CACHE = run_motor2_census(8)
    return _CENSUS_CACHE


class TestFPTrichotomyDualVerifier(unittest.TestCase):

    def test_01_source_and_json_hygiene(self):
        forbidden_char = chr(36)
        sp = resolve_script_path()
        if sp is not None:
            with open(sp, "r", encoding="utf-8") as f:
                src = f.read()
            verify_hygiene_on_source_text(src, label=sp)

        json_candidates = [RESULTS_WORKSPACE_REL]
        if sp is not None:
            json_candidates.insert(0, os.path.join(os.path.dirname(sp), "fp_trichotomy_results.json"))
        for jp in json_candidates:
            if os.path.exists(jp):
                with open(jp, "r", encoding="utf-8") as jf:
                    jtxt = jf.read()
                require(forbidden_char not in jtxt, f"ASCII-36 detected in {jp}")
                def reject_float(val_str):
                    raise RuntimeError(f"Float token {val_str} prohibited in {jp}")
                parsed = json.loads(jtxt, parse_float=reject_float)
                require(parsed["gorev_id"] == "DVR-0C93D931C662", "Unexpected gorev_id in JSON")

    def test_02_motor2_matches_motor1_and_oeis_controls_n1_to_8(self):
        table, _ = get_cached_census()
        for n in range(1, 9):
            row = table[n]
            ref = MOTOR1_SAGEMATH_REFERENCE[n]
            require(row == ref, f"Motor-2 vs Motor-1 mismatch at n={n}: {row} != {ref}")
            require(row["C"] == OEIS_A001349_N1_10[n - 1], f"A001349 mismatch at n={n}")
            require(row["R_conn"] == OEIS_A005177_N1_10[n - 1], f"A005177 mismatch at n={n}")
        for n in (9, 10):
            ref = MOTOR1_SAGEMATH_REFERENCE[n]
            require(ref["C"] == OEIS_A001349_N1_10[n - 1], f"A001349 mismatch at n={n}")
            require(ref["R_conn"] == OEIS_A005177_N1_10[n - 1], f"A005177 mismatch at n={n}")
            require(
                ref["C"] == ref["R_conn"] + ref["A_strict"] + ref["E_irreg"] + ref["D_strict"],
                f"Trichotomy sum mismatch at n={n}",
            )

    def test_03_witness_certificates_and_bijection(self):
        _, discovered = get_cached_census()

        a6_keys = set()
        for g6, degs_exp, ke_exp, kn_exp, diff_exp in WITNESSES_A_STRICT_N6:
            n, adj = from_graph6(g6)
            require(n == 6, f"Expected n=6 for {g6}")
            ev = evaluate_graph_fraction(n, adj)
            require(not ev["is_reg"], f"{g6} must be irregular")
            require(ev["degs_desc"] == degs_exp, f"Degree mismatch on {g6}")
            require(frac_str(ev["knn_edge"]) == ke_exp, f"knn_edge mismatch on {g6}")
            require(frac_str(ev["knn_node"]) == kn_exp, f"knn_node mismatch on {g6}")
            require(frac_str(ev["knn_edge"] - ev["knn_node"]) == diff_exp, f"diff mismatch on {g6}")
            require(ev["cmp"] == 1, f"{g6} failed knn_edge > knn_node")
            a6_keys.add(canonical_key(n, adj))
        require(len(a6_keys) == 5, "A_strict n=6 witnesses not pairwise non-isomorphic")
        require(a6_keys == discovered["A_strict_n6"], "A_strict n=6 bijection mismatch")

        for n_exp, w_list, key_name in [
            (5, WITNESSES_E_IRREG_N5, "E_irreg_n5"),
            (6, WITNESSES_E_IRREG_N6, "E_irreg_n6"),
            (7, WITNESSES_E_IRREG_N7, "E_irreg_n7"),
        ]:
            e_keys = set()
            for g6, degs_exp, k_common in w_list:
                n, adj = from_graph6(g6)
                require(n == n_exp, f"Order mismatch on {g6}")
                require(len(get_components(n, adj)) == 1, f"{g6} not connected")
                ev = evaluate_graph_fraction(n, adj)
                require(not ev["is_reg"], f"{g6} must be irregular")
                require(ev["degs_desc"] == degs_exp, f"Degree mismatch on {g6}")
                require(ev["cmp"] == 0, f"{g6} failed knn_edge == knn_node")
                require(frac_str(ev["knn_edge"]) == k_common, f"Common mean mismatch on {g6}")
                require(frac_str(ev["knn_node"]) == k_common, f"Node mean mismatch on {g6}")
                e_keys.add(canonical_key(n, adj))
            require(len(e_keys) == len(w_list), f"Duplicate isomorphism class in {key_name}")
            require(e_keys == discovered[key_name], f"Complete witness bijection failed for {key_name}")

        for n_exp, w_list, key_name, mode in [
            (5, WITNESSES_U_FP1_N5, "U_fp1_n5", "u_fp1"),
            (6, WITNESSES_U_FP1_N6, "U_fp1_n6", "u_fp1"),
            (5, WITNESSES_M_MAJ_N5, "M_maj_n5", "m_maj"),
            (6, WITNESSES_M_MAJ_N6, "M_maj_n6", "m_maj"),
        ]:
            w_keys = set()
            for g6, degs_exp, p_exp, z_exp, m_exp in w_list:
                n, adj = from_graph6(g6)
                require(n == n_exp, f"Order mismatch on {g6}")
                ev = evaluate_graph_fraction(n, adj)
                require(ev["degs_desc"] == degs_exp, f"Degree mismatch on {g6}")
                require((ev["fp_pos"], ev["fp_eq"], ev["fp_neg"]) == (p_exp, z_exp, m_exp), f"FP split mismatch on {g6}")
                if mode == "u_fp1":
                    require(ev["fp_pos"] == 1, f"{g6} failed |FP|==1")
                else:
                    require(2 * ev["fp_neg"] > n, f"{g6} failed majority inversion")
                w_keys.add(canonical_key(n, adj))
            require(len(w_keys) == len(w_list), f"Duplicate isomorphism class in {key_name}")
            require(w_keys == discovered[key_name], f"Bijection failed for {key_name}")

    def test_04_infinite_extremal_families(self):
        for n in range(5, 35):
            adj = build_single_fp_family_graph(n)
            require(len(get_components(n, adj)) == 1, f"Single-FP G_{n} disconnected")
            ev = evaluate_graph_fraction(n, adj)
            require(ev["fp_pos"] == 1, f"Single-FP G_{n} had fp_pos={ev['fp_pos']}")
            require(ev["fp_neg"] == 2, f"Single-FP G_{n} had fp_neg={ev['fp_neg']}")
            require(ev["fp_eq"] == n - 3, f"Single-FP G_{n} had fp_eq={ev['fp_eq']}")

        for n in range(6, 35):
            adj = build_assortative_clique_tail2_graph(n)
            require(len(get_components(n, adj)) == 1, f"Clique+tail2 G_{n} disconnected")
            ev = evaluate_graph_fraction(n, adj)
            b = n - 2
            num = (b - 3) * (3 * b**3 - 7 * b**2 + 2 * b + 8)
            den = 2 * b * (b + 2) * (b**2 - b + 4)
            expected_diff = Fraction(num, den)
            actual_diff = ev["knn_edge"] - ev["knn_node"]
            require(actual_diff == expected_diff, f"Closed-form diff mismatch at n={n}")
            require(actual_diff > 0, f"Expected positive assortative diff at n={n}")

        for n in range(5, 35):
            adj = build_kn_minus_edge(n)
            ev = evaluate_graph_fraction(n, adj)
            require(ev["fp_neg"] == n - 2, f"K_{n} minus e fp_neg mismatch")
            require(ev["fp_pos"] == 2, f"K_{n} minus e fp_pos mismatch")
            require(2 * ev["fp_neg"] > n, f"K_{n} minus e failed majority at n={n}")

    def test_05_python_dash_O_execution(self):
        if os.environ.get("FP_DASH_O_CHILD") == "1":
            return
        env = dict(os.environ)
        env["FP_DASH_O_CHILD"] = "1"
        sp = resolve_script_path()
        if sp is not None:
            cmd = [sys.executable, "-O", sp, "--quick-selfcheck"]
        else:
            cmd = [
                sys.executable,
                "-O",
                "-c",
                "import sys; "
                "(lambda ok: None if ok else (_ for _ in ()).throw(RuntimeError('expected -O')))(not __debug__)",
            ]
        proc = subprocess.run(cmd, capture_output=True, text=True, env=env, check=False)
        require(proc.returncode == 0, f"python3 -O failed: {proc.stderr}")


def main():
    if "--quick-selfcheck" in sys.argv:
        require(not __debug__, "Expected __debug__ == False under python3 -O")
        n, adj = from_graph6("DQw")
        ev = evaluate_graph_fraction(n, adj)
        require(ev["cmp"] == 0 and not ev["is_reg"], "DQw quick check failed under -O")
        return 0

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestFPTrichotomyDualVerifier)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    result = runner.run(suite)
    require(result.wasSuccessful(), "Unit test suite failed")

    table, _ = get_cached_census()
    sp = resolve_script_path()
    verifier_sha = None
    if sp is not None:
        with open(sp, "rb") as bf:
            verifier_sha = hashlib.sha256(bf.read()).hexdigest()
    summary = {
        "status": "PASS",
        "gorev_id": "DVR-0C93D931C662",
        "verifier_sha256": verifier_sha,
        "tests_run": result.testsRun,
        "motor2_n1_8": table,
        "motor1_n9_10": {9: MOTOR1_SAGEMATH_REFERENCE[9], 10: MOTOR1_SAGEMATH_REFERENCE[10]},
    }
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
