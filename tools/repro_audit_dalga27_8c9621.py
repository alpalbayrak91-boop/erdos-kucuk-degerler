#!/usr/bin/env python3
"""
Erdos Problem 272 - FLEX-OM-DERIN-38A8F707
COI=0 Bagimsiz Yeniden Uretim, Kapsam Boslugu Kapatma ve Kanonik Kopru Dogrulayicisi
Hedef Teslim : V15-TUR-20261214081312-8C9621 (E272-CEPHEA1-K6-DALGA27-ULTRA5-20261214)
Denetci      : faruki985310 (Model: Carbon, COI=0 vs ultra-5 / fsporkulubu9)
Tarih        : 2026-12-19
Hijyen       : python3 -O uyumlu (0 ast.Assert), chr(36) == 0 (yalniz USD).
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import math
import os
import time
import unittest
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

PINNED_AUTHOR_MANIFEST: Dict[str, Tuple[int, str]] = {
    "e272/teslim/CEPHE_A1_K6_DALGA27_ULTRA5_20261214.md": (
        16984,
        "f19255a37a1c74a5bc108c1130e86c6d35fa883f3528b6cf304f623d443f7f54",
    ),
    "e272/lean/Erdos272_CepheA1_K6_Dalga27B_ExtendedRayAllLe9_C44Closure_Ultra5_20261214.lean": (
        225543,
        "ab3f1b59961bb68e753fb0d1dd0e99465149e3e59595d13bda4670593f7f95a2",
    ),
    "e272/lean/Erdos272_CepheA1_K6_Dalga27A_MantelK4Free_C45_Zone2Le11_Ultra5_20261214.lean": (
        443308,
        "76267cfd81b8fc32090bc1a827660581487bb12f815b520802c5e07369a78a2f",
    ),
    "e272/lean/Erdos272_CepheA1_K6_Dalga27_Ultra5_20261214_derleme.log": (
        268,
        "b013fe05eac0c244a319d508f0d0938774b2745e7f9505bef5fe431433ed3bea",
    ),
    "e272/kod/k6_ultra5_dalga27_verify_20261214.cpp": (
        10070,
        "a9289d6df1489bb144fc2e36ee8a6fc2c506ca8c700a366117445fcfba8b7669",
    ),
    "e272/kod/k6_ultra5_dalga27_verify_20261214.log": (
        232,
        "0b869ca0308849fad7af76a784cfed949c8e0509e678566849530defa92156de",
    ),
    "e272/kod/k6_ultra5_dalga27_cleanroom_20261214.py": (
        5095,
        "952bed6ddb601c9ea9c06397d97a18578a41cfcb81d00a9149af4fa4d6b1fc3f",
    ),
    "e272/kod/k6_ultra5_dalga27_cleanroom_20261214.log": (
        91,
        "b7aaf670a6ac09a1bd1f33e841826255223fdd7ebe0c0f93650a95bafb399711",
    ),
}

OEIS_A213434_N1_TO_7: List[int] = [1, 2, 7, 41, 388, 5789, 133501]


def require_true(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"DOGRULAMA_HATASI: {msg}")


def check_self_hygiene(source_text: Optional[str] = None) -> Dict[str, int]:
    if source_text is None:
        with open(__file__, "r", encoding="utf-8") as f:
            src = f.read()
    else:
        src = source_text
    tree = ast.parse(src)
    assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    chr36_count = sum(1 for ch in src if ord(ch) == 36)
    require_true(assert_nodes == 0, f"Betikte ast.Assert bulundu: {assert_nodes}")
    require_true(chr36_count == 0, f"Betikte chr(36) bulundu: {chr36_count}")
    return {"ast_assert_count": assert_nodes, "chr36_count": chr36_count}


def strip_lean_comments(text: str) -> str:
    out: List[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_str:
                out.append(" ")
                if ch == "\\" and i + 1 < n:
                    out.append(" ")
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
                continue
            if ch == '"':
                in_str = True
                out.append(" ")
                i += 1
                continue
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
                continue
            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
    return "".join(out)


def tokenize_identifiers(code_no_comments: str) -> List[str]:
    cleaned = []
    for ch in code_no_comments:
        if ch.isalnum() or ch in ("_", "'"):
            cleaned.append(ch)
        else:
            cleaned.append(" ")
    return "".join(cleaned).split()


def scan_lean_file(path: str) -> Dict[str, object]:
    with open(path, "rb") as fb:
        raw = fb.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8")
    chr36 = sum(1 for ch in text if ord(ch) == 36)
    stripped = strip_lean_comments(text)
    tokens = tokenize_identifiers(stripped)
    lines_stripped = stripped.splitlines()
    orig_lines = text.splitlines()
    decide_lines: List[Dict[str, object]] = []
    theorem_count = 0
    lemma_count = 0
    print_axioms_count = 0
    for idx, line in enumerate(lines_stripped, 1):
        ltoks = tokenize_identifiers(line)
        sline = line.strip()
        if sline.startswith("theorem ") or sline.startswith("private theorem "):
            theorem_count += 1
        if sline.startswith("lemma ") or sline.startswith("private lemma "):
            lemma_count += 1
        if sline.startswith("#print axioms "):
            print_axioms_count += 1
        if "decide" in ltoks:
            decide_lines.append({"line": idx, "code": orig_lines[idx - 1].strip()})
    return {
        "bytes": len(raw),
        "lines": len(orig_lines),
        "sha256": sha256,
        "chr36_count": chr36,
        "theorem_count": theorem_count,
        "lemma_count": lemma_count,
        "print_axioms_count": print_axioms_count,
        "sorry_tokens": tokens.count("sorry"),
        "admit_tokens": tokens.count("admit"),
        "sorryAx_tokens": tokens.count("sorryAx"),
        "axiom_decl_lines": sum(
            1 for ln in lines_stripped if ln.strip().startswith("axiom ")
        ),
        "native_decide_tokens": tokens.count("native_decide"),
        "decide_tokens": tokens.count("decide"),
        "decide_lines": decide_lines,
    }


def is_ap_set(s: Iterable[int]) -> bool:
    arr = sorted(set(s))
    k = len(arr)
    if k == 0:
        return False
    if k <= 2:
        return True
    d = arr[1] - arr[0]
    if d <= 0:
        return False
    return all(arr[i] - arr[i - 1] == d for i in range(2, k))


def family_metrics(members: Sequence[Set[int]]) -> Dict[str, object]:
    fsets = [frozenset(m) for m in members]
    b_set = list(dict.fromkeys(fsets))
    require_true(len(b_set) >= 1, "Bos aile gecersiz")
    u_set: Set[int] = set().union(*b_set)
    core_set: Set[int] = set(b_set[0]).intersection(*b_set[1:])
    y_set = u_set - core_set
    legal = True
    for i in range(len(b_set)):
        for j in range(i + 1, len(b_set)):
            if not is_ap_set(b_set[i] & b_set[j]):
                legal = False
                break
        if not legal:
            break
    all_ap = all(is_ap_set(x) for x in b_set)
    y_sorted = sorted(y_set)
    ntp_pairs: Set[Tuple[int, int]] = set()
    tau2_pairs: Set[Tuple[int, int]] = set()
    for idx_a in range(len(y_sorted)):
        a = y_sorted[idx_a]
        for idx_b in range(idx_a + 1, len(y_sorted)):
            b = y_sorted[idx_b]
            cov = any((a in x and b in x) for x in b_set)
            if not cov:
                continue
            disj = any((a not in x and b not in x) for x in b_set)
            if disj:
                ntp_pairs.add((a, b))
            else:
                tau2_pairs.add((a, b))
    m_card = len(b_set)
    phi_val = 3 + len(ntp_pairs) - m_card
    psi_val = 1 + len(y_set) + len(ntp_pairs) - m_card
    return {
        "m": m_card,
        "u_card": len(u_set),
        "core": sorted(core_set),
        "y_card": len(y_set),
        "legal": legal,
        "all_ap": all_ap,
        "ntp_card": len(ntp_pairs),
        "tau2_card": len(tau2_pairs),
        "ntp_pairs": ntp_pairs,
        "tau2_pairs": tau2_pairs,
        "phi": phi_val,
        "psi": psi_val,
    }


def coupled_r_clique_fixed_point(
    core_pair: Tuple[int, int], clique: Tuple[int, ...]
) -> Optional[List[Set[int]]]:
    r = len(clique)
    i0, i1 = core_pair
    w_sets: List[Set[int]] = []
    for k in range(r):
        s = {i0, i1}
        for t in range(r):
            if t != k:
                s.add(clique[t])
        w_sets.append(s)

    changed = True
    while changed:
        changed = False
        for a in range(r):
            ca = clique[a]
            wa = w_sets[a]
            for b in range(a + 1, r):
                cb = clique[b]
                wb = w_sets[b]
                inter = sorted(wa & wb)
                mn = inter[0]
                mx = inter[-1]
                g = 0
                for x in inter[1:]:
                    g = math.gcd(g, x - mn)
                    if g == 1:
                        break
                if mn <= ca <= mx and (ca - mn) % g == 0:
                    return None
                if mn <= cb <= mx and (cb - mn) % g == 0:
                    return None
                for v in range(mn, mx + 1, g):
                    if v not in wa:
                        wa.add(v)
                        changed = True
                    if v not in wb:
                        wb.add(v)
                        changed = True
    return w_sets


def extend_fixed_point_to_all_ap(
    n_univ: int, clique: Tuple[int, ...], w_fixed: Sequence[Set[int]]
) -> Optional[Tuple[int, List[Tuple[int, ...]]]]:
    r = len(clique)
    ext_choices: List[List[Tuple[int, ...]]] = []
    for k in range(r):
        req = sorted(w_fixed[k])
        forbid = clique[k]
        lo, hi = req[0], req[-1]
        diff_g = 0
        for x in req[1:]:
            diff_g = math.gcd(diff_g, x - lo)
        k_opts: List[Tuple[int, ...]] = []
        for step in range(1, diff_g + 1):
            if diff_g % step != 0:
                continue
            if lo <= forbid <= hi and (forbid - lo) % step == 0:
                continue
            l_min = lo
            while l_min - step >= 0 and (l_min - step) != forbid:
                l_min -= step
            r_max = hi
            while r_max + step < n_univ and (r_max + step) != forbid:
                r_max += step
            for a0 in range(l_min, lo + 1, step):
                for b0 in range(hi, r_max + 1, step):
                    k_opts.append(tuple(range(a0, b0 + 1, step)))
        if not k_opts:
            return None
        ext_choices.append(k_opts)

    best_phi = 10**9
    best_fam: Optional[List[Tuple[int, ...]]] = None
    for prod in itertools.product(*ext_choices):
        leg = True
        for a in range(r):
            sa = set(prod[a])
            for b in range(a + 1, r):
                if not is_ap_set(sa & set(prod[b])):
                    leg = False
                    break
            if not leg:
                break
        if leg:
            met = family_metrics([set(s) for s in prod])
            phi_cur = int(met["phi"])
            if phi_cur < best_phi:
                best_phi = phi_cur
                best_fam = list(prod)
    if best_fam is None:
        return None
    return best_phi, best_fam


def scan_coupled_clique_on_universe(
    n_univ: int, r_clique: int
) -> Tuple[int, List[Tuple[Tuple[int, int], Tuple[int, ...], List[Set[int]]]]]:
    total_pairs = 0
    hits: List[Tuple[Tuple[int, int], Tuple[int, ...], List[Set[int]]]] = []
    idx_range = list(range(r_clique + 2))
    part_splits = [
        ((i, j), tuple(t for t in idx_range if t != i and t != j))
        for i in range(r_clique + 2)
        for j in range(i + 1, r_clique + 2)
    ]
    for comb in itertools.combinations(range(n_univ), r_clique + 2):
        for (i, j), rest in part_splits:
            total_pairs += 1
            core_pair = (comb[i], comb[j])
            clique = tuple(comb[t] for t in rest)
            fp = coupled_r_clique_fixed_point(core_pair, clique)
            if fp is not None:
                hits.append((core_pair, clique, fp))
    return total_pairs, hits


def verify_s1_exact_partition_and_phi_thresholds() -> Dict[str, object]:
    _, r2_n3 = scan_coupled_clique_on_universe(3, 2)
    _, r2_n4 = scan_coupled_clique_on_universe(4, 2)
    require_true(len(r2_n3) == 0 and len(r2_n4) > 0, "r=2 Legal esigi N=4 olmali")
    r2_ap_ok = any(
        extend_fixed_point_to_all_ap(4, clq, fp) is not None for _, clq, fp in r2_n4
    )
    require_true(r2_ap_ok, "r=2 AllMembersAP esigi N=4 olmali")

    _, r3_n6 = scan_coupled_clique_on_universe(6, 3)
    _, r3_n7 = scan_coupled_clique_on_universe(7, 3)
    require_true(len(r3_n6) == 0 and len(r3_n7) > 0, "r=3 Legal esigi N=7 olmali")
    r3_ap_ok = any(
        extend_fixed_point_to_all_ap(7, clq, fp) is not None for _, clq, fp in r3_n7
    )
    require_true(r3_ap_ok, "r=3 AllMembersAP esigi N=7 olmali")

    checked_n19, hits_n19 = scan_coupled_clique_on_universe(19, 4)
    require_true(checked_n19 == 406980, f"N=19 kontrol sayisi 406980 olmali: {checked_n19}")
    checked_le_18 = sum(15 * math.comb(n_cur, 6) for n_cur in range(6, 19))
    require_true(checked_le_18 == 755820, f"N<=18 kontrol sayisi 755820 olmali: {checked_le_18}")
    require_true(
        checked_le_18 + checked_n19 == 1162800,
        "6<=N<=19 toplam kontrol 1162800 olmali",
    )

    hits_le_18 = [h for h in hits_n19 if max(max(h[0]), max(h[1])) < 18]
    require_true(
        len(hits_le_18) == 0,
        f"N<=18 uzerinde 0-AllMembersAP Legal K4 bile 0 olmali: {len(hits_le_18)}",
    )
    require_true(len(hits_n19) == 18, f"N=19 Legal K4 sayisi 18 olmali: {len(hits_n19)}")

    min_legal_u = 10**9
    min_legal_phi = 10**9
    min_legal_witness: Optional[Dict[str, object]] = None
    min_ap_phi = 10**9
    min_ap_witness: Optional[Dict[str, object]] = None
    ap_extensible_count = 0

    for core_pair, clique, fp_sets in hits_n19:
        met_fp = family_metrics(fp_sets)
        require_true(bool(met_fp["legal"]), "Sabit-nokta ailesi Legal olmali")
        for a, b in itertools.combinations(clique, 2):
            require_true((min(a, b), max(a, b)) in met_fp["tau2_pairs"], "K4 kenari tau2 icinde olmali")
        if (int(met_fp["u_card"]), int(met_fp["phi"])) < (min_legal_u, min_legal_phi):
            min_legal_u = int(met_fp["u_card"])
            min_legal_phi = int(met_fp["phi"])
            min_legal_witness = {
                "core": list(core_pair),
                "clique": list(clique),
                "members": [sorted(s) for s in fp_sets],
                "u_card": met_fp["u_card"],
                "all_ap": met_fp["all_ap"],
                "ntp_card": met_fp["ntp_card"],
                "phi": met_fp["phi"],
                "psi": met_fp["psi"],
            }
        ext_res = extend_fixed_point_to_all_ap(19, clique, fp_sets)
        if ext_res is not None:
            ap_extensible_count += 1
            phi_ap, fam_ap = ext_res
            met_ap = family_metrics([set(s) for s in fam_ap])
            require_true(bool(met_ap["legal"]) and bool(met_ap["all_ap"]), "AP uzatimi gecersiz")
            if phi_ap < min_ap_phi:
                min_ap_phi = phi_ap
                min_ap_witness = {
                    "core": list(core_pair),
                    "clique": list(clique),
                    "members": [list(s) for s in fam_ap],
                    "u_card": met_ap["u_card"],
                    "ntp_card": met_ap["ntp_card"],
                    "phi": met_ap["phi"],
                    "psi": met_ap["psi"],
                }

    require_true(
        ap_extensible_count == 18,
        f"18 sabit noktanin tumu AllMembersAP ailesine genislemeli: {ap_extensible_count}",
    )
    require_true(min_ap_phi == 84, f"Minimum AllMembersAP Phi=84 olmali: {min_ap_phi}")
    require_true(
        min_legal_u == 15 and min_legal_phi == 46,
        f"Minimum Legal sabit-nokta |U|=15, Phi=46 olmali: u={min_legal_u}, phi={min_legal_phi}",
    )

    fam_c45 = [
        set(range(2, 19)),
        set(range(0, 19, 3)),
        set(range(0, 19, 2)),
        set(range(0, 13)),
    ]
    met_c45 = family_metrics(fam_c45)
    require_true(
        bool(met_c45["legal"]) and bool(met_c45["all_ap"]) and met_c45["phi"] == 89,
        "famC45 Phi=89 dogrulamasi basarisiz",
    )

    return {
        "thresholds_r2_r3_r4_legal": [4, 7, 19],
        "thresholds_r2_r3_r4_all_ap": [4, 7, 19],
        "n_le_18_pairs_checked": checked_le_18,
        "n_eq_19_pairs_checked": checked_n19,
        "n_6_to_19_total_pairs_checked": checked_le_18 + checked_n19,
        "n_le_18_coupled_k4_hits": len(hits_le_18),
        "n_eq_19_coupled_k4_hits": len(hits_n19),
        "n_eq_19_all_ap_extensible_hits": ap_extensible_count,
        "famC45_phi": met_c45["phi"],
        "min_all_ap_n19_witness": min_ap_witness,
        "non_contiguous_legal_u15_witness": min_legal_witness,
    }


def verify_s2_three_tier_triangle_free_and_oeis_a213434() -> Dict[str, object]:
    tf_counts: List[int] = []
    sharp_plus2_counts: List[int] = []
    tier1_fail = 0
    tier2_fail = 0
    tier3_fail = 0

    for n in range(1, 8):
        tf_n = 0
        sharp_n = 0
        binom_n2 = n * (n - 1) // 2

        def dfs(u: int, v: int, adj: List[int], e_count: int) -> None:
            nonlocal tf_n, sharp_n, tier1_fail, tier2_fail, tier3_fail
            if u == n - 1:
                tf_n += 1
                mu = binom_n2 - e_count
                if n > mu + 2:
                    tier1_fail += 1
                if n == mu + 2:
                    sharp_n += 1
                if n >= 5 and n > mu + 1:
                    tier2_fail += 1
                if n >= 6 and n > mu:
                    tier3_fail += 1
                return
            nu, nv = (u + 1, u + 2) if v == n - 1 else (u, v + 1)
            dfs(nu, nv, adj, e_count)
            if (adj[u] & adj[v]) == 0:
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u
                dfs(nu, nv, adj, e_count + 1)
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u

        if n == 1:
            tf_n = 1
            sharp_n = 0
        else:
            dfs(0, 1, [0] * n, 0)
        tf_counts.append(tf_n)
        sharp_plus2_counts.append(sharp_n)

    require_true(
        tf_counts == OEIS_A213434_N1_TO_7,
        f"OEIS A213434 sayilari uyusmadi: {tf_counts}",
    )
    require_true(
        sharp_plus2_counts == [0, 1, 3, 3, 0, 0, 0],
        f"Keskin esitlik n=mu+2 dagilimi uyusmadi: {sharp_plus2_counts}",
    )
    require_true(
        tier1_fail == 0 and tier2_fail == 0 and tier3_fail == 0,
        "Uc-kademeli Mantel komsuluk esitsizligi ihlali",
    )

    b_2k2 = [
        {0, 3, 6, 9, 12},
        {0, 4, 8, 12},
        {0, 2, 4, 6, 8, 10, 12},
    ]
    met_2k2 = family_metrics(b_2k2)
    require_true(bool(met_2k2["legal"]) and bool(met_2k2["all_ap"]), "b_2k2 Legal+AllAP olmali")
    tau2_2k2: Set[Tuple[int, int]] = set(met_2k2["tau2_pairs"])  # type: ignore[arg-type]
    core_2k2 = set(met_2k2["core"])  # type: ignore[arg-type]
    s0_violations = 0
    s0_pairs_tested = 0
    for u_v in sorted(set().union(*b_2k2) - core_2k2):
        v_u = {
            w
            for (a, b) in tau2_2k2
            for w in ([b] if a == u_v else ([a] if b == u_v else []))
        }
        for q_edge in tau2_2k2:
            if q_edge[0] not in v_u and q_edge[1] not in v_u and u_v not in q_edge:
                s0_pairs_tested += 1
                for x_mem in b_2k2:
                    if x_mem.issubset(core_2k2 | v_u):
                        s0_violations += 1
    require_true(s0_pairs_tested > 0 and s0_violations == 0, "S_0 = bos yasasi ihlali")

    return {
        "oeis_a213434_n1_to_7": tf_counts,
        "sum_n1_to_6_python_cleanroom": sum(tf_counts[:6]),
        "sum_n1_to_7_cpp_full": sum(tf_counts),
        "sharp_du_eq_mu_plus_2_n1_to_7": sharp_plus2_counts,
        "tier1_du_le_mu_plus_2_failures": tier1_fail,
        "tier2_du_ge_5_le_mu_plus_1_failures": tier2_fail,
        "tier3_du_ge_6_le_mu_failures": tier3_fail,
        "s0_empty_opposite_tau2_checks": s0_pairs_tested,
        "s0_empty_violations": s0_violations,
    }


def is_ext_inj_class_ab(a: int, b: int) -> bool:
    if a + b < 3 or (a == 2 and b == 2):
        return False
    if a == 0 or b == 0 or math.gcd(a, b) == 1:
        return True
    if a >= 3 and a == b and a % 2 == 1:
        return True
    if a >= 4 and a == b and a % 2 == 0:
        return True
    if b >= 2 and a == 2 * b:
        return True
    if a >= 2 and b == 2 * a:
        return True
    if b >= 2 and b % 2 == 0 and a == 3 * b:
        return True
    if a >= 2 and a % 2 == 0 and b == 3 * a:
        return True
    return False


def is_ext_inj_class_13_ab(a: int, b: int) -> bool:
    if is_ext_inj_class_ab(a, b):
        return True
    if a + b < 3 or (a == 2 and b == 2):
        return False
    if b >= 3 and b % 2 == 1 and a == 3 * b:
        return True
    if a >= 3 and a % 2 == 1 and b == 3 * a:
        return True
    if b >= 4 and b % 2 == 0 and 2 * a == 3 * b:
        return True
    if a >= 4 and a % 2 == 0 and 3 * a == 2 * b:
        return True
    if b >= 2 and a == 4 * b:
        return True
    if a >= 2 and b == 4 * a:
        return True
    if b >= 2 and a == 5 * b:
        return True
    if a >= 2 and b == 5 * a:
        return True
    return False


def c_ray_points(c: int, a: int, b: int, d: int) -> FrozenSet[int]:
    left = [c - i * d for i in range(1, a + 1)]
    right = [c + j * d for j in range(1, b + 1)]
    return frozenset(left + right)


def phi_ray_extended(c: int, a: int, b: int, d: int) -> Tuple[int, int]:
    if a == 0:
        return (c + d, c + b * d)
    if b == 0:
        return (c - a * d, c - d)
    if math.gcd(a, b) == 1:
        return (c - a * d, c + b * d)
    if a >= 3 and a == b and a % 2 == 1:
        return (c - a * d, c - (a - 1) * d)
    if a >= 4 and a == b and a % 2 == 0:
        return (c + (a - 1) * d, c + a * d)
    if b >= 2 and a == 2 * b:
        return (c - 2 * b * d, c - (2 * b - 1) * d)
    if a >= 2 and b == 2 * a:
        return (c + 2 * d, c + (2 * a - 1) * d)
    if b >= 2 and b % 2 == 0 and a == 3 * b:
        return (c - (3 * b - 1) * d, c - 2 * d)
    if a >= 2 and a % 2 == 0 and b == 3 * a:
        return (c + 3 * d, c + (3 * a - 1) * d)
    raise ValueError(f"7-bolgeli sinif disi (a,b)=({a},{b})")


def phi_ray_extended_13(c: int, a: int, b: int, d: int) -> Tuple[int, int]:
    if is_ext_inj_class_ab(a, b):
        return phi_ray_extended(c, a, b, d)
    if b >= 3 and b % 2 == 1 and a == 3 * b:
        return (c - (3 * b - 2) * d, c - 2 * d)
    if a >= 3 and a % 2 == 1 and b == 3 * a:
        return (c + 3 * d, c + (3 * a - 2) * d)
    if b >= 4 and b % 2 == 0 and 2 * a == 3 * b:
        return (c - (a - 1) * d, c - 3 * d)
    if a >= 4 and a % 2 == 0 and 3 * a == 2 * b:
        return (c + a * d, c + (a + 1) * d)
    if b >= 2 and a == 4 * b:
        return (c - (4 * b - 1) * d, c - 4 * d)
    if a >= 2 and b == 4 * a:
        return (c + 4 * d, c + (4 * a - 1) * d)
    if b >= 2 and a == 5 * b:
        return (c - (5 * b - 1) * d, c - 5 * d)
    if a >= 2 and b == 5 * a:
        return (c + 5 * d, c + (5 * a - 1) * d)
    raise ValueError(f"15-bolgeli sinif disi (a,b)=({a},{b})")


def hopcroft_karp_full_left_matching(adj: Dict[Tuple[int, int], List[Tuple[int, int]]]) -> int:
    pair_u: Dict[Tuple[int, int], Optional[Tuple[int, int]]] = {u: None for u in adj}
    pair_v: Dict[Tuple[int, int], Optional[Tuple[int, int]]] = {}
    dist: Dict[Optional[Tuple[int, int]], int] = {}
    inf = 10**9

    def bfs() -> bool:
        queue: List[Tuple[int, int]] = []
        for u in adj:
            if pair_u[u] is None:
                dist[u] = 0
                queue.append(u)
            else:
                dist[u] = inf
        dist[None] = inf
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            if dist[u] < dist[None]:
                for v in adj[u]:
                    pu = pair_v.get(v, None)
                    if dist.get(pu, inf) == inf:
                        dist[pu] = dist[u] + 1
                        if pu is not None:
                            queue.append(pu)
        return dist[None] != inf

    def dfs(u: Optional[Tuple[int, int]]) -> bool:
        if u is None:
            return True
        for v in adj[u]:
            pu = pair_v.get(v, None)
            if dist.get(pu, inf) == dist[u] + 1 and dfs(pu):
                pair_v[v] = u
                pair_u[u] = v
                return True
        dist[u] = inf
        return False

    matched = 0
    while bfs():
        for u in adj:
            if pair_u[u] is None and dfs(u):
                matched += 1
    return matched


def verify_s3_multicenter_mixed_ray_and_scalefree_matching() -> Dict[str, object]:
    for a in range(10):
        for b in range(10):
            if 3 <= a + b <= 9 and not (a == 2 and b == 2):
                require_true(is_ext_inj_class_ab(a, b), f"({a},{b}) 7-bolgede kapsanmali")

    len10_omissions = [
        (a, 10 - a) for a in range(11) if not is_ext_inj_class_ab(a, 10 - a)
    ]
    require_true(
        len10_omissions == [(2, 8), (4, 6), (6, 4), (8, 2)],
        f"|L|=10 tam 4 istisna olmali: {len10_omissions}",
    )

    covered_13 = 0
    for a in range(14):
        for b in range(14 - a):
            if 3 <= a + b <= 13 and not (a == 2 and b == 2):
                require_true(is_ext_inj_class_13_ab(a, b), f"({a},{b}) 15-bolgede kapsanmali")
                covered_13 += 1
    require_true(covered_13 == 98, f"3<=a+b<=13 pencere-disi sekil sayisi 98 olmali: {covered_13}")

    len14_omissions = [
        (a, 14 - a) for a in range(15) if not is_ext_inj_class_13_ab(a, 14 - a)
    ]
    require_true(
        len14_omissions == [(2, 12), (4, 10), (6, 8), (8, 6), (10, 4), (12, 2)],
        f"|L|=14 tam 6 istisna olmali: {len14_omissions}",
    )

    centers = [-37, 0, 50, 100]
    total_rays_checked = 0
    total_rays13_checked = 0
    for c in centers:
        seen7: Dict[Tuple[int, int], Tuple[int, int, int]] = {}
        for a in range(19):
            for b in range(19):
                if not is_ext_inj_class_ab(a, b):
                    continue
                for d in range(1, 13):
                    total_rays_checked += 1
                    u, v = phi_ray_extended(c, a, b, d)
                    require_true(u < v, f"Siralama hatasi: {u} >= {v}")
                    ray = c_ray_points(c, a, b, d)
                    require_true(u in ray and v in ray, "phi cifti isin altkumesi degil")
                    require_true(not is_ap_set([u, v, c]), "phi cifti c-iyi cikti")
                    require_true((u, v) not in seen7, f"7-bolge carpisma: {(a,b,d)}")
                    seen7[(u, v)] = (a, b, d)

        seen13: Dict[Tuple[int, int], Tuple[int, int, int]] = {}
        for a in range(25):
            for b in range(25):
                if not is_ext_inj_class_13_ab(a, b):
                    continue
                for d in range(1, 13):
                    total_rays13_checked += 1
                    u, v = phi_ray_extended_13(c, a, b, d)
                    require_true(u < v, f"15-bolge siralama hatasi: {u} >= {v}")
                    ray = c_ray_points(c, a, b, d)
                    require_true(u in ray and v in ray, "phi13 cifti isin altkumesi degil")
                    require_true(not is_ap_set([u, v, c]), "phi13 cifti c-iyi cikti")
                    require_true(
                        (u, v) not in seen13,
                        f"15-bolge carpisma: {(a,b,d)} vs {seen13.get((u,v))}",
                    )
                    seen13[(u, v)] = (a, b, d)

    require_true(total_rays_checked == 13056, f"7-bolge toplam isin 13056 olmali: {total_rays_checked}")

    p_l1 = phi_ray_extended(8, 2, 1, 2)
    p_l2 = phi_ray_extended(8, 4, 2, 1)
    require_true(p_l1 == (4, 10) and p_l2 == (4, 5) and p_l1 != p_l2, "C44 cozumu hatali")

    b0_sets = [
        {0, 6, 12, 18},
        {0, 3, 6, 9, 12, 15},
        {0, 2, 4, 6},
    ]
    met_b0 = family_metrics(b0_sets)
    require_true(
        bool(met_b0["legal"]) and bool(met_b0["all_ap"]) and int(met_b0["psi"]) >= 0,
        "B0 Legal + AllMembersAP + Psi>=0 olmali",
    )
    u0: Set[int] = set().union(*b0_sets)
    c0 = 8
    require_true(c0 not in u0, "c0=8 U(B0) disinda olmali")
    ntp_b0: Set[Tuple[int, int]] = set(met_b0["ntp_pairs"])  # type: ignore[arg-type]
    internal_rays = [(4, 0, 2), (2, 1, 4), (3, 0, 2)]
    int_bad_pairs: Set[Tuple[int, int]] = set()
    for a, b, d in internal_rays:
        rpts = c_ray_points(c0, a, b, d)
        require_true(rpts.issubset(u0), f"Ic isin {(a,b,d)} U0 icinde degil")
        bp = phi_ray_extended_13(c0, a, b, d)
        require_true(bp not in ntp_b0, "Ic kotu cift ntp icinde olmamali")
        int_bad_pairs.add(bp)
    require_true(
        len(int_bad_pairs) == len(internal_rays),
        "Ic isinlarin c0-kotu ciftleri ikili ayrik olmali",
    )

    ext_pool: List[Tuple[int, int, int]] = []
    multi_hit_tangent_in_pool = 0
    len10_to_13_in_pool = 0
    for a in range(14):
        for b in range(14 - a):
            if not (3 <= a + b <= 13 and is_ext_inj_class_13_ab(a, b)):
                continue
            for d in range(1, 7):
                rpts = c_ray_points(c0, a, b, d)
                if rpts.issubset(u0):
                    continue
                u_p, v_p = phi_ray_extended_13(c0, a, b, d)
                if not ({u_p, v_p}.issubset(u0)):
                    ext_pool.append((a, b, d))
                    if len(rpts & u0) >= 2:
                        multi_hit_tangent_in_pool += 1
                    if a + b >= 10:
                        len10_to_13_in_pool += 1
    require_true(
        multi_hit_tangent_in_pool >= 40 and len10_to_13_in_pool >= 40,
        f"Teget havuzu yetersiz: multi={multi_hit_tangent_in_pool}, len10_13={len10_to_13_in_pool}",
    )

    seed = 20261219
    mixed_families_checked = 0
    multi_hit_rays_sampled = 0
    len10_13_rays_sampled = 0
    sigma_failures = 0
    for _ in range(1000):
        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
        k_ext = 4 + (seed % 10)
        chosen_ext: List[Tuple[int, int, int]] = []
        used_idx: Set[int] = set()
        for _j in range(k_ext):
            seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
            idx = seed % len(ext_pool)
            if idx not in used_idx:
                used_idx.add(idx)
                chosen_ext.append(ext_pool[idx])
        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
        chosen_int = internal_rays[: (seed % 4)]
        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
        chosen_win = [(2, 2, d_w) for d_w in range(1, 1 + (seed % 3))]

        g_rays: List[FrozenSet[int]] = []
        for a, b, d in chosen_ext:
            rp = c_ray_points(c0, a, b, d)
            if len(rp & u0) >= 2:
                multi_hit_rays_sampled += 1
            if a + b >= 10:
                len10_13_rays_sampled += 1
            g_rays.append(rp)
        for a, b, d in chosen_int:
            g_rays.append(c_ray_points(c0, a, b, d))
        for a, b, d in chosen_win:
            g_rays.append(c_ray_points(c0, a, b, d))
        g_unique = list(dict.fromkeys(g_rays))

        bad_g: Set[Tuple[int, int]] = set()
        win_cnt = 0
        for L in g_unique:
            ls = sorted(L)
            if (
                len(ls) == 4
                and ls[0] + ls[3] == 2 * c0
                and ls[1] + ls[2] == 2 * c0
                and (c0 - ls[1]) * 2 == (c0 - ls[0])
            ):
                win_cnt += 1
            for i_l in range(len(ls)):
                for j_l in range(i_l + 1, len(ls)):
                    if not is_ap_set([ls[i_l], ls[j_l], c0]):
                        bad_g.add((ls[i_l], ls[j_l]))
        bad_minus_ntp = bad_g - ntp_b0
        sigma_val = len(g_unique) - win_cnt - len(bad_minus_ntp)
        if sigma_val > 0:
            sigma_failures += 1
        mixed_families_checked += 1

    require_true(sigma_failures == 0, f"Karma isin sigma ihlali: {sigma_failures}")

    adj_shapes: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for a in range(41):
        for b in range(41 - a):
            if a + b < 3 or (a == 2 and b == 2):
                continue
            sigs: Set[Tuple[int, int]] = set()
            for i in range(2, a + 1):
                for j in range(1, i):
                    if 2 * j != i and math.gcd(i, j) == 1:
                        sigs.add((-i, -j))
            for j in range(2, b + 1):
                for i in range(1, j):
                    if 2 * i != j and math.gcd(i, j) == 1:
                        sigs.add((i, j))
            for i in range(1, a + 1):
                for j in range(1, b + 1):
                    if i != j and math.gcd(i, j) == 1:
                        sigs.add((-i, j))
            adj_shapes[(a, b)] = sorted(sigs)
    matched_shapes = hopcroft_karp_full_left_matching(adj_shapes)
    require_true(
        matched_shapes == len(adj_shapes) and len(adj_shapes) == 854,
        f"Olcek-serbest aralarinda-asal eslesme 854/854 olmali: {matched_shapes}/{len(adj_shapes)}",
    )

    return {
        "centers_tested": centers,
        "total_canonical_rays_7region_checked": total_rays_checked,
        "total_canonical_rays_15region_len13_checked": total_rays13_checked,
        "len10_exact_four_omissions_7region": [list(x) for x in len10_omissions],
        "len13_shapes_covered_15region": covered_13,
        "len14_exact_six_omissions_15region": [list(x) for x in len14_omissions],
        "c44_phi_l1_l2": [list(p_l1), list(p_l2)],
        "b0_all_ap_metrics": {
            "m": met_b0["m"],
            "core": met_b0["core"],
            "y_card": met_b0["y_card"],
            "ntp_card": met_b0["ntp_card"],
            "phi": met_b0["phi"],
            "psi": met_b0["psi"],
        },
        "multi_hit_tangent_pool_size": multi_hit_tangent_in_pool,
        "len10_to_13_tangent_pool_size": len10_to_13_in_pool,
        "mixed_internal_tangent_families_checked": mixed_families_checked,
        "multi_hit_tangent_rays_sampled": multi_hit_rays_sampled,
        "len10_to_13_rays_sampled": len10_13_rays_sampled,
        "mixed_sigma_failures": sigma_failures,
        "scalefree_coprime_matching_le40": {
            "shapes_total": len(adj_shapes),
            "shapes_matched": matched_shapes,
        },
    }


def run_full_audit(
    workspace_root: Optional[str] = None, self_source: Optional[str] = None
) -> Dict[str, object]:
    t0 = time.perf_counter()
    hygiene = check_self_hygiene(self_source)
    manifest_report: Dict[str, object] = {"checked": False, "changed_author_files": 0, "files": {}}
    lean_scans: Dict[str, object] = {}

    if workspace_root is not None and os.path.isdir(os.path.join(workspace_root, "e272")):
        changed = 0
        files_out: Dict[str, object] = {}
        for rel_path, (exp_bytes, exp_sha) in PINNED_AUTHOR_MANIFEST.items():
            abs_p = os.path.join(workspace_root, rel_path)
            if os.path.isfile(abs_p):
                with open(abs_p, "rb") as fb:
                    raw = fb.read()
                act_bytes = len(raw)
                act_sha = hashlib.sha256(raw).hexdigest()
                ok = (act_bytes == exp_bytes) and (act_sha == exp_sha)
                if not ok:
                    changed += 1
                files_out[rel_path] = {
                    "bytes": act_bytes,
                    "sha256": act_sha,
                    "matches_pinned": ok,
                }
                if rel_path.endswith(".lean"):
                    lean_scans[rel_path] = scan_lean_file(abs_p)
            else:
                changed += 1
                files_out[rel_path] = {"missing": True}
        bridge_rel = "e272/denetim_flex_om_derin_38a8f707/Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean"
        bridge_abs = os.path.join(workspace_root, bridge_rel)
        if os.path.isfile(bridge_abs):
            lean_scans[bridge_rel] = scan_lean_file(bridge_abs)
            require_true(
                lean_scans[bridge_rel]["decide_tokens"] == 0
                and lean_scans[bridge_rel]["sorry_tokens"] == 0
                and lean_scans[bridge_rel]["chr36_count"] == 0,
                "Kanonik Finset kopru dosyasinda hijyen ihlali",
            )
        require_true(changed == 0, f"Yazar dosyalarinda fark/eksik: {changed}")
        manifest_report = {
            "checked": True,
            "changed_author_files": changed,
            "files": files_out,
        }

    s1 = verify_s1_exact_partition_and_phi_thresholds()
    s2 = verify_s2_three_tier_triangle_free_and_oeis_a213434()
    s3 = verify_s3_multicenter_mixed_ray_and_scalefree_matching()
    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "package": "FLEX-OM-DERIN-38A8F707",
        "target_episode": "V15-TUR-20261214081312-8C9621",
        "auditor_account": "faruki985310@gmail.com",
        "auditor_model": "Carbon",
        "coi": 0,
        "elapsed_sec": elapsed,
        "self_hygiene": hygiene,
        "manifest_report": manifest_report,
        "lean_lexical_scans": lean_scans,
        "s1_coupled_k4_and_phi": s1,
        "s2_mantel_and_oeis_a213434": s2,
        "s3_extended_rays_and_mixed_sigma": s3,
    }


class TestDalga27ForensicAudit(unittest.TestCase):
    def test_end_to_end_forensic_suite(self) -> None:
        ws_default = "/home/alp/workspace/agent-hub/projects"
        ws = ws_default if os.path.isdir(os.path.join(ws_default, "e272")) else None
        res = run_full_audit(ws)
        self.assertEqual(res["self_hygiene"]["ast_assert_count"], 0)
        self.assertEqual(res["self_hygiene"]["chr36_count"], 0)
        self.assertEqual(res["s1_coupled_k4_and_phi"]["n_le_18_pairs_checked"], 755820)
        self.assertEqual(res["s1_coupled_k4_and_phi"]["n_eq_19_pairs_checked"], 406980)
        self.assertEqual(res["s1_coupled_k4_and_phi"]["min_all_ap_n19_witness"]["phi"], 84)
        self.assertEqual(
            res["s1_coupled_k4_and_phi"]["non_contiguous_legal_u15_witness"]["u_card"], 15
        )
        self.assertEqual(
            res["s2_mantel_and_oeis_a213434"]["sum_n1_to_7_cpp_full"], 139729
        )
        self.assertEqual(
            res["s2_mantel_and_oeis_a213434"]["s0_empty_violations"], 0
        )
        self.assertEqual(
            res["s3_extended_rays_and_mixed_sigma"]["len10_exact_four_omissions_7region"],
            [[2, 8], [4, 6], [6, 4], [8, 2]],
        )
        self.assertEqual(
            res["s3_extended_rays_and_mixed_sigma"]["len13_shapes_covered_15region"],
            98,
        )
        self.assertEqual(
            res["s3_extended_rays_and_mixed_sigma"]["mixed_sigma_failures"], 0
        )
        self.assertEqual(
            res["s3_extended_rays_and_mixed_sigma"]["scalefree_coprime_matching_le40"][
                "shapes_matched"
            ],
            854,
        )


def main() -> None:
    parser = argparse.ArgumentParser(
        description="COI=0 Dalga 27 (V15-TUR-20261214081312-8C9621) Bagimsiz Dogrulayici"
    )
    parser.add_argument(
        "--workspace",
        default="/home/alp/workspace/agent-hub/projects",
        help="Proje calisma alani koku",
    )
    parser.add_argument(
        "--json-out",
        default="",
        help="Istege bagli JSON cikti yolu",
    )
    args = parser.parse_args()
    ws = args.workspace if os.path.isdir(os.path.join(args.workspace, "e272")) else None
    res = run_full_audit(ws)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(res, f, indent=2, ensure_ascii=False)
    print(
        f"REPRO_AUDIT_D27_OK elapsed={res['elapsed_sec']}s "
        f"s1_le18={res['s1_coupled_k4_and_phi']['n_le_18_pairs_checked']} "
        f"s1_n19={res['s1_coupled_k4_and_phi']['n_eq_19_pairs_checked']} "
        f"min_ap_phi={res['s1_coupled_k4_and_phi']['min_all_ap_n19_witness']['phi']} "
        f"u15_phi={res['s1_coupled_k4_and_phi']['non_contiguous_legal_u15_witness']['phi']} "
        f"s2_tf={res['s2_mantel_and_oeis_a213434']['sum_n1_to_7_cpp_full']} "
        f"s3_rays7={res['s3_extended_rays_and_mixed_sigma']['total_canonical_rays_7region_checked']} "
        f"s3_rays15={res['s3_extended_rays_and_mixed_sigma']['total_canonical_rays_15region_len13_checked']} "
        f"s3_mixed={res['s3_extended_rays_and_mixed_sigma']['mixed_internal_tangent_families_checked']} "
        f"sf40={res['s3_extended_rays_and_mixed_sigma']['scalefree_coprime_matching_le40']['shapes_matched']}"
    )


if __name__ == "__main__":
    main()
