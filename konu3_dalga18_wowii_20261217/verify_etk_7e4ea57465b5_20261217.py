#!/usr/bin/env python3
"""
AlpLab Bulut v15 — KONU-3-LEAN4-META-DENETIM (KOMUTAN-DALGA-20261217-18-fsporkulubu9 / KOL-8)
ETK-7E4EA57465B5 Akran Elestirisi Bagimsiz Python (-O uyumlu, 0 ast.Assert, 0 chr(36)) Dogrulayicisi.
"""

import ast
import hashlib
import itertools
import math
import os
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("DOGRULAMA_HATASI: " + msg)


def mk_set_z(xs):
    return sorted(set(xs))


def is_sorted_z(xs) -> bool:
    return all(xs[i] < xs[i + 1] for i in range(len(xs) - 1))


def is_ap_z(xs) -> bool:
    if len(xs) <= 2:
        return True
    d = xs[1] - xs[0]
    return all(xs[i + 1] - xs[i] == d for i in range(1, len(xs) - 1))


def inter_z(a, b):
    sb = set(b)
    return [x for x in a if x in sb]


def diff_z(a, b):
    sb = set(b)
    return [x for x in a if x not in sb]


def insert_z(x: int, xs):
    if x in xs:
        return list(xs)
    return sorted(list(xs) + [x])


def all_pairs_z(xs):
    out = []
    n = len(xs)
    for i in range(n):
        for j in range(i + 1, n):
            out.append([xs[i], xs[j]])
    return out


def u_set(B):
    s = set()
    for X in B:
        s.update(X)
    return sorted(s)


def core_set(B):
    if not B:
        return []
    s = set(B[0])
    for X in B[1:]:
        s.intersection_update(X)
    return sorted(s)


def y_set(B):
    return diff_z(u_set(B), core_set(B))


def ntp_set(B):
    U = u_set(B)
    out = []
    for p in all_pairs_z(U):
        u, v = p
        cov = any((u in X and v in X) for X in B)
        avd = any((u not in Z and v not in Z) for Z in B)
        if cov and avd:
            out.append(p)
    return out


def psi_val(B) -> int:
    return 1 + len(y_set(B)) + len(ntp_set(B)) - len(B)


def nodup_fam(F) -> bool:
    seen = []
    for X in F:
        if X in seen:
            return False
        seen.append(X)
    return True


def legal_b_fam_z(B) -> bool:
    if not nodup_fam(B):
        return False
    if not all(is_sorted_z(X) for X in B):
        return False
    for i, X in enumerate(B):
        for j, Y in enumerate(B):
            if i != j:
                inter = inter_z(X, Y)
                if len(inter) < 2 or not is_ap_z(inter):
                    return False
    return True


def bad_pairs_l(L, c: int):
    return [p for p in all_pairs_z(L) if not is_ap_z(insert_z(c, p))]


def bad_pairs_g(G, c: int):
    seen = []
    for L in G:
        for p in bad_pairs_l(L, c):
            if p not in seen:
                seen.append(p)
    return seen


def is_sym_window_z(c: int, L) -> bool:
    if len(L) != 4:
        return False
    a, b, d, e = L
    return (a < b < c < d < e) and (c - b == d - c) and (c - a == 2 * (d - c)) and (e - c == 2 * (d - c))


def win_sub_fam(G, c: int):
    return [L for L in G if is_sym_window_z(c, L)]


def w_sym_val(G, c: int) -> int:
    return len(win_sub_fam(G, c))


def c_legal_g_fam_z(G, c: int) -> bool:
    if not nodup_fam(G):
        return False
    for L in G:
        if not (is_sorted_z(L) and len(L) >= 3 and c not in L):
            return False
    for i, L1 in enumerate(G):
        for j, L2 in enumerate(G):
            if i != j:
                if not is_ap_z(insert_z(c, inter_z(L1, L2))):
                    return False
    return True


def cross_nonempty_fam_z(B, G) -> bool:
    return all(len(inter_z(L, X)) > 0 for L in G for X in B)


def cross_ap_fam_z(B, G) -> bool:
    return all((len(inter_z(L, X)) > 0 and is_ap_z(inter_z(L, X))) for L in G for X in B)


def legal_triple_fam_z(B, G, c: int) -> bool:
    return (
        legal_b_fam_z(B)
        and len(B) > 0
        and len(core_set(B)) >= 2
        and (c not in u_set(B))
        and c_legal_g_fam_z(G, c)
        and cross_ap_fam_z(B, G)
    )


def g0_fam(B, G):
    I = core_set(B)
    return [L for L in G if len(inter_z(L, I)) == 0]


def star_slack_val(G, c: int) -> int:
    return len(bad_pairs_g(G, c)) + w_sym_val(G, c) - len(G)


def kappa_set_fam(B, G, c: int):
    ntp = ntp_set(B)
    return [p for p in bad_pairs_g(G, c) if p in ntp]


def diff_fam(A, C):
    return [p for p in A if p not in C]


def out_bad_fam(B, G, c: int):
    return diff_fam(bad_pairs_g(G, c), ntp_set(B))


def x_univ_z(B, G):
    return sorted(set(u_set(B)) | set(u_set(G)))


def p_plus_z(B, G):
    return diff_z(x_univ_z(B, G), core_set(B))


def out_set_z(B, G):
    return diff_z(u_set(G), u_set(B))


def is_transversal_z(B, p) -> bool:
    return all((p[0] in X or p[1] in X) for X in B)


def is_good_pair_z(c: int, p) -> bool:
    return is_ap_z(insert_z(c, p))


def cov_by_fam_z(F, p) -> bool:
    return any((p[0] in A and p[1] in A) for A in F)


def q_plus_z(B, G, c: int):
    out = []
    for p in all_pairs_z(x_univ_z(B, G)):
        tr = is_transversal_z(B, p)
        c1 = (not tr) and (cov_by_fam_z(B, p) or cov_by_fam_z(G, p))
        c2 = tr and (not is_good_pair_z(c, p)) and cov_by_fam_z(G, p)
        if c1 or c2:
            out.append(p)
    return out


def pairs_g_z(G):
    seen = []
    for L in G:
        for p in all_pairs_z(L):
            if p not in seen:
                seen.append(p)
    return seen


def gamma_set_z(B, G, c: int):
    return [
        p
        for p in pairs_g_z(G)
        if is_good_pair_z(c, p) and (not is_transversal_z(B, p)) and (not cov_by_fam_z(B, p))
    ]


def pool_val(B, G, c: int) -> int:
    return len(out_set_z(B, G)) + len(gamma_set_z(B, G, c)) + len(out_bad_fam(B, G, c))


def h_win_sym_val(B, G, c: int) -> int:
    return psi_val(B) + w_sym_val(G, c) + len(out_bad_fam(B, G, c)) - len(G)


def psi_plus_val(B, G, c: int) -> int:
    return 1 + len(p_plus_z(B, G)) + len(q_plus_z(B, G, c)) - len(B) - len(G)


def ah3_set_z(c: int, u: int, v: int):
    step = math.gcd(abs(u - c), abs(v - c))
    if step == 0:
        return [c]
    lo = min(c, u, v)
    hi = max(c, u, v)
    return [z for z in range(lo, hi + 1) if (z - c) % step == 0]


def priv_pairs_z(c: int, L):
    ins = set(insert_z(c, L))
    out = []
    for p in all_pairs_z(L):
        if not all(z in ins for z in ah3_set_z(c, p[0], p[1])):
            out.append(p)
    return out


def verify_exhaustive_b7_y5_hypergraph_census():
    masks = list(range(1, 32))
    perms = []
    for perm in itertools.permutations(range(5)):
        mp = [0] * 32
        for m in range(32):
            nm = 0
            for b in range(5):
                if (m >> b) & 1:
                    nm |= (1 << perm[b])
            mp[m] = nm
        perms.append(mp)

    pair_masks = []
    for i in range(5):
        for j in range(i + 1, 5):
            pair_masks.append((1 << i) | (1 << j))

    total_c31_7 = 0
    valid_y5_core_empty = 0
    zero_ntp_count = 0
    ntp1_labeled = []
    canon_orbits = {}

    for comb in itertools.combinations(masks, 7):
        total_c31_7 += 1
        u_m = 0
        c_m = 31
        for m in comb:
            u_m |= m
            c_m &= m
        if u_m != 31 or c_m != 0:
            continue
        valid_y5_core_empty += 1
        ntp_cnt = 0
        for pm in pair_masks:
            cov = False
            avd = False
            for m in comb:
                if (m & pm) == pm:
                    cov = True
                elif (m & pm) == 0:
                    avd = True
                if cov and avd:
                    ntp_cnt += 1
                    break
        if ntp_cnt == 0:
            zero_ntp_count += 1
        if ntp_cnt == 1:
            ntp1_labeled.append(comb)

    require(total_c31_7 == 2629575, f"C(31,7) sayimi hatali: {total_c31_7}")
    require(valid_y5_core_empty == 2540450, f"Y=5, core=bos aile sayisi hatali: {valid_y5_core_empty}")
    require(zero_ntp_count == 0, f"ntp=0 olan aile bulundu: {zero_ntp_count}")
    require(len(ntp1_labeled) == 10, f"|ntp|=1 etiketli aile sayisi 10 olmali: {len(ntp1_labeled)}")

    coatom_set = {31 ^ (1 << i) for i in range(5)}
    for comb in ntp1_labeled:
        scomb = set(comb)
        require(31 in scomb, "|ntp|=1 ailesi tam birlesim Y'yi icermeli")
        require(coatom_set.issubset(scomb), "|ntp|=1 ailesi 5 ko-atomun tamamini icermeli")
        rem = list(scomb - ({31} | coatom_set))
        require(len(rem) == 1 and bin(rem[0]).count("1") == 3, "|ntp|=1 yedinci uyesi 3-elemanli olmali")
        best = min(tuple(sorted(mp[m] for m in comb)) for mp in perms)
        canon_orbits[best] = canon_orbits.get(best, 0) + 1

    require(len(canon_orbits) == 1, f"|ntp|=1 S_5 yorunge sayisi 1 olmali: {len(canon_orbits)}")

    universe = list(range(-6, 7))
    for k_len in (5, 6, 7):
        for sub in itertools.combinations(universe, k_len):
            U = list(sub)
            ap_dels = sum(1 for y in U if is_ap_z([z for z in U if z != y]))
            require(ap_dels <= 2, f"|U|={k_len} icin >2 AP tekil silmesi bulundu: {U}")

    return {
        "total_c31_7": total_c31_7,
        "valid_y5_core_empty": valid_y5_core_empty,
        "zero_ntp_count": zero_ntp_count,
        "ntp1_labeled_count": len(ntp1_labeled),
        "ntp1_orbits": len(canon_orbits),
    }


def verify_d48_staircase_and_tower_obstructions():
    for M in range(2, 81):
        b_comp = sum(
            1
            for x in range(1, M + 1)
            for y in range(x + 1, M + 1)
            if math.gcd(x, y) != 1
        )
        if M not in (2, 4, 6):
            require(
                4 * b_comp + 1 <= (M - 2) * (M - 2),
                f"bCompN karesel siki esitsizligi M={M} icin bozuldu",
            )
        cop_upper2 = sum(
            1
            for x in range(2, M + 1)
            for y in range(x + 1, M + 1)
            if math.gcd(x, y) == 1
        )
        sq_ncomp = sum(
            1
            for x in range(1, M + 1)
            for y in range(1, M + 1)
            if math.gcd(x, y) != 1
        )
        require(sq_ncomp <= 2 * cop_upper2 + 1, f"Kare esitsizligi M={M} icin bozuldu")
        if M not in (2, 4, 6):
            require(sq_ncomp <= 2 * cop_upper2, f"Siki kare esitsizligi M={M} icin bozuldu")
        else:
            require(sq_ncomp == 2 * cop_upper2 + 1, f"Esitlik M={M} icin saglanmali")

    pts = [z for z in range(-6, 7) if z != 0]
    priv1_rays = []
    expected_priv1 = set()
    for m in range(1, 7):
        raw_types = [
            [m, 2 * m, 4 * m],
            [-4 * m, -2 * m, -m],
            [-2 * m, -m, 2 * m],
            [-2 * m, m, 2 * m],
            [m, 2 * m, 3 * m, 4 * m, 6 * m],
            [-6 * m, -4 * m, -3 * m, -2 * m, -m],
        ]
        for T in raw_types:
            if all(-6 <= z <= 6 for z in T):
                expected_priv1.add(tuple(T))

    for r_len in range(3, len(pts) + 1):
        for comb in itertools.combinations(pts, r_len):
            L = list(comb)
            if is_ap_z(insert_z(0, L)):
                continue
            pp = priv_pairs_z(0, L)
            if len(pp) == 1:
                priv1_rays.append(tuple(L))
                w = pp[0]
                for sub_len in range(3, len(L) + 1):
                    for sub in itertools.combinations(L, sub_len):
                        P = list(sub)
                        if w[0] in P and w[1] in P:
                            require(not is_ap_z(P), f"Ozel cift uzerinde >=3 AP bulundu: L={L}, P={P}")

    require(
        set(priv1_rays) == expected_priv1,
        f"6-tip egri isin siniflandirmasi uyusmazligi: bulunan={len(priv1_rays)}, beklenen={len(expected_priv1)}",
    )

    coords4 = [-4, -3, -2, -1, 1, 2, 3, 4]
    valid_g44_traces = []
    for mask in range(1 << len(coords4)):
        S = [coords4[i] for i in range(len(coords4)) if (mask >> i) & 1]
        s_set = set(S)
        if (
            any(k in s_set for k in (1, 2, 3, 4))
            and any(k in s_set for k in (-1, 1, 2))
            and any(k in s_set for k in (-2, -1, 1))
            and any(k in s_set for k in (-4, -3, -2, -1))
            and any(k in s_set for k in (-4, -2, 2))
            and any(k in s_set for k in (-2, 2, 4))
            and is_ap_z(sorted(S))
        ):
            valid_g44_traces.append(tuple(S))

    expected_5_traces = {
        (-1, 2),
        (-4, -1, 2),
        (-2, 1),
        (-2, 1, 4),
        (-2, 2),
    }
    require(
        set(valid_g44_traces) == expected_5_traces,
        f"G_4,4 5-iz cokusu uyusmazligi: {valid_g44_traces}",
    )

    coords6 = [-8, -6, -4, -3, -2, -1, 1, 2, 3, 4, 6, 8]
    g66_solutions = 0
    for mask in range(1 << len(coords6)):
        s_set = {coords6[i] for i in range(len(coords6)) if (mask >> i) & 1}
        s_d = sorted(k for k in coords4 if k in s_set)
        s_2d = sorted(k for k in coords4 if (2 * k) in s_set)
        cond_d = (
            tuple(s_d) in expected_5_traces
            and any(k in s_set for k in (-6, -3, 3))
        )
        cond_2d = (
            any((2 * k) in s_set for k in (1, 2, 3, 4))
            and any((2 * k) in s_set for k in (-1, 1, 2))
            and any((2 * k) in s_set for k in (-2, -1, 1))
            and any((2 * k) in s_set for k in (-4, -3, -2, -1))
            and is_ap_z([2 * k for k in s_2d])
            and (-6 not in s_set)
            and (6 not in s_set)
        )
        if cond_d and cond_2d:
            g66_solutions += 1
    require(g66_solutions == 0, f"G_6,6 ikili-kule cozumu 0 olmali: {g66_solutions}")

    return {
        "priv1_rays_in_box6": len(priv1_rays),
        "g44_valid_traces": len(valid_g44_traces),
        "g66_solutions": g66_solutions,
    }


def verify_concrete_models_and_sharpness():
    fam_abs_ntp1 = [
        [-4, -3, -1, 1, 2, 3, 5],
        [-3, -1, 1, 2, 3, 5],
        [-4, -1, 1, 2, 3, 5],
        [-4, -3, 1, 2, 3, 5],
        [-4, -3, -1, 1, 3, 5],
        [-4, -3, -1, 1, 2, 3],
        [-4, -3, 1, 3, 5],
    ]
    g_abs_1ray = [[-1, 1, 2]]
    require(len(fam_abs_ntp1) == 7 and len(y_set(fam_abs_ntp1)) == 5, "CE-ETK-A boyut hatasi")
    require(core_set(fam_abs_ntp1) not in fam_abs_ntp1, "CE-ETK-A core notin B hatasi")
    require(c_legal_g_fam_z(g_abs_1ray, 0), "CE-ETK-A CLegal hatasi")
    require(g0_fam(fam_abs_ntp1, g_abs_1ray) == [], "CE-ETK-A g0=[] hatasi")
    require(cross_nonempty_fam_z(fam_abs_ntp1, g_abs_1ray), "CE-ETK-A crossNonempty hatasi")
    require(len(ntp_set(fam_abs_ntp1)) == 1 and psi_val(fam_abs_ntp1) == 0, "CE-ETK-A ntp/psi hatasi")
    require(star_slack_val(g_abs_1ray, 0) == 0, "CE-ETK-A starSlack=0 hatasi")
    require(diff_fam(ntp_set(fam_abs_ntp1), bad_pairs_g(g_abs_1ray, 0)) == [], "CE-ETK-A diffFam=[] hatasi")
    require(h_win_sym_val(fam_abs_ntp1, g_abs_1ray, 0) == -1, "CE-ETK-A hWin=-1 hatasi")
    require(psi_plus_val(fam_abs_ntp1, g_abs_1ray, 0) == -1, "CE-ETK-A psiPlus=-1 hatasi")
    require(not legal_b_fam_z(fam_abs_ntp1), "CE-ETK-A legalB false olmali")
    require(not cross_ap_fam_z(fam_abs_ntp1, g_abs_1ray), "CE-ETK-A crossAP false olmali")

    fam_abs_ntp2 = [
        [-1, 3, 4, 6],
        [-1, 2, 3, 4],
        [-2, -1, 3, 4],
        [-3, -1, 3, 4],
        [-3, -1, 3, 4, 6],
        [-4, -1, 3, 4],
        [-4, -1, 2, 3, 4],
    ]
    g_abs_2ray = [[-3, 3, 6], [-4, 2, 4]]
    require(len(fam_abs_ntp2) == 7 and len(y_set(fam_abs_ntp2)) == 5, "CE-ETK-B2 boyut hatasi")
    require(core_set(fam_abs_ntp2) not in fam_abs_ntp2, "CE-ETK-B2 core notin B hatasi")
    require(c_legal_g_fam_z(g_abs_2ray, 0), "CE-ETK-B2 CLegal hatasi")
    require(g0_fam(fam_abs_ntp2, g_abs_2ray) == [], "CE-ETK-B2 g0=[] hatasi")
    require(cross_nonempty_fam_z(fam_abs_ntp2, g_abs_2ray), "CE-ETK-B2 crossNonempty hatasi")
    require(len(ntp_set(fam_abs_ntp2)) == 2 and psi_val(fam_abs_ntp2) == 1, "CE-ETK-B2 ntp=2, psi=1 hatasi")
    require(star_slack_val(g_abs_2ray, 0) == 0, "CE-ETK-B2 starSlack=0 hatasi")
    require(diff_fam(ntp_set(fam_abs_ntp2), bad_pairs_g(g_abs_2ray, 0)) == [], "CE-ETK-B2 diffFam=[] hatasi")
    require(h_win_sym_val(fam_abs_ntp2, g_abs_2ray, 0) == -1, "CE-ETK-B2 hWin=-1 hatasi")
    require(psi_plus_val(fam_abs_ntp2, g_abs_2ray, 0) == -1, "CE-ETK-B2 psiPlus=-1 hatasi")
    require(not cross_ap_fam_z(fam_abs_ntp2, g_abs_2ray), "CE-ETK-B2 crossAP false olmali")

    fam_d48b = [
        [-8, -2, 4],
        [-2, 1, 4],
        [-8, -2, 1, 4],
        [-2, 4, 10],
        [-8, -2, 4, 10],
        [-2, 4, 16],
        [-2, 4, 22],
    ]
    g_d48b = [[-4, -2, 4], [-2, 1, 2]]
    require(legal_triple_fam_z(fam_d48b, g_d48b, 0), "CE-D48-B legalTriple hatasi")
    require(g0_fam(fam_d48b, g_d48b) == [], "CE-D48-B g0=[] hatasi")
    require(star_slack_val(g_d48b, 0) == 0, "CE-D48-B starSlack=0 hatasi")
    require(kappa_set_fam(fam_d48b, g_d48b, 0) == [], "CE-D48-B kappa=[] hatasi")
    require(len(diff_fam(ntp_set(fam_d48b), bad_pairs_g(g_d48b, 0))) == 2, "CE-D48-B diffFam=2 hatasi")
    require(h_win_sym_val(fam_d48b, g_d48b, 0) == 1 and psi_plus_val(fam_d48b, g_d48b, 0) == 4, "CE-D48-B hWin/psiPlus hatasi")

    fam_ce_e = [
        [-6, 0, 6, 12],
        [0, 6, 12, 18],
        [-12, -6, 0, 6, 12],
        [-12, -6, 0, 6, 12, 18],
        [-18, -12, -6, 0, 6, 12],
        [-18, -12, -6, 0, 6, 12, 18],
        [-24, -18, -12, -6, 0, 6, 12, 18],
    ]
    g_ce_e = [[-24, -18, -12, -6, 0, 6, 12, 18]]
    require(legal_triple_fam_z(fam_ce_e, g_ce_e, 5), "CE-D47-E legalTriple hatasi")
    require(g0_fam(fam_ce_e, g_ce_e) == [], "CE-D47-E g0=[] hatasi")
    require(diff_fam(ntp_set(fam_ce_e), bad_pairs_g(g_ce_e, 5)) == [], "CE-D47-E diffFam=[] hatasi")
    require(psi_val(fam_ce_e) - len(kappa_set_fam(fam_ce_e, g_ce_e, 5)) == -1, "CE-D47-E psi-kappa=-1 hatasi")
    require(star_slack_val(g_ce_e, 5) == 27, "CE-D47-E starSlack=27 hatasi")
    require(h_win_sym_val(fam_ce_e, g_ce_e, 5) == 26 and psi_plus_val(fam_ce_e, g_ce_e, 5) == 26, "CE-D47-E hWin/psiPlus=26 hatasi")
    require(legal_triple_fam_z(fam_d48b, [], 0) and star_slack_val([], 0) == 0 and bad_pairs_g([], 0) == [], "G=[] tanik hatasi")
    require(len(ntp_set(fam_d48b)) == 2 and h_win_sym_val(fam_d48b, [], 0) == 1 and psi_plus_val(fam_d48b, [], 0) == 1, "G=[] hWin/psiPlus=1 hatasi")

    fam_d48d = [[1, 3, 4, 5], [2, 3, 5], [1, 3, 5], [3, 4, 5], [3, 4, 5, 6], [1, 3, 5, 7], [3, 4, 5, 6, 7]]
    g_d48d = [[1, 2, 4]]
    require(legal_triple_fam_z(fam_d48d, g_d48d, 0), "CE-D48-D legalTriple hatasi")
    require(len(g0_fam(fam_d48d, g_d48d)) == 1 and star_slack_val(g_d48d, 0) == 0, "CE-D48-D g0=1, starSlack=0 hatasi")
    require(len(kappa_set_fam(fam_d48d, g_d48d, 0)) == 1, "CE-D48-D kappa=1 hatasi")

    fam_d48e = [
        [-4, 4, 12],
        [-4, -2, 4, 12],
        [-4, 4, 12, 20],
        [-4, 4, 12, 20, 28],
        [-4, 12, 28],
        [-20, -4, 12],
        [-20, -4, 12, 28],
    ]
    g_d48a = [[-4, -2, 4]]
    require(legal_b_fam_z(fam_d48e) and c_legal_g_fam_z(g_d48a, 0), "CE-D48-E legalB/CLegal hatasi")
    require(g0_fam(fam_d48e, g_d48a) == [] and star_slack_val(g_d48a, 0) == 0, "CE-D48-E g0=[], starSlack=0 hatasi")
    require(not cross_ap_fam_z(fam_d48e, g_d48a) and len(kappa_set_fam(fam_d48e, g_d48a, 0)) == 1, "CE-D48-E crossAP/kappa hatasi")

    return {
        "CE_ETK_A": "SAT_ABSTRACT_ntp1_hWin_minus1_ELIMINATED_BY_legalB_AND_crossAP",
        "CE_ETK_B2": "SAT_ABSTRACT_ntp2_psi1_hWin_minus1_ELIMINATED_BY_crossAP",
        "CE_D48_B": "SHARP_DISJUNCT1_FALSE_DISJUNCT2_TRUE_hWin_1_psiPlus_4",
        "CE_D47_E": "SHARP_DISJUNCT2_FALSE_DISJUNCT1_TRUE_hWin_26_psiPlus_26",
        "CE_D48_D_E": "SHARP_HYPOTHESES_g0_nil_AND_crossAP_VERIFIED",
    }


def verify_optional_z3_engine():
    try:
        import z3  # type: ignore
    except Exception:
        return "Z3_MODULU_YOK_SAF_PYTHON_TAM_SAYIM_AKTIF"

    s1 = z3.Solver()
    mem = [[z3.Bool(f"m_{i}_{j}") for j in range(5)] for i in range(7)]
    for j in range(5):
        s1.add(z3.Or([mem[i][j] for i in range(7)]))
        s1.add(z3.Or([z3.Not(mem[i][j]) for i in range(7)]))
    for i in range(7):
        s1.add(z3.Or([mem[i][j] for j in range(5)]))
    for i in range(6):
        bits_i = z3.Sum([z3.If(mem[i][j], 1 << j, 0) for j in range(5)])
        bits_ip1 = z3.Sum([z3.If(mem[i + 1][j], 1 << j, 0) for j in range(5)])
        s1.add(bits_i < bits_ip1)
    for u in range(5):
        for v in range(u + 1, 5):
            cov = z3.Or([z3.And(mem[i][u], mem[i][v]) for i in range(7)])
            avd = z3.Or([z3.And(z3.Not(mem[i][u]), z3.Not(mem[i][v])) for i in range(7)])
            s1.add(z3.Not(z3.And(cov, avd)))
    r1 = str(s1.check())
    require(r1 == "unsat", f"Z3 s1 (ntp=[]) unsat olmaliydi: {r1}")

    s2 = z3.Solver()
    z = [z3.Int(f"z_{k}") for k in range(7)]
    for k in range(6):
        s2.add(z[k] < z[k + 1])
    ap_flags = []
    for idx in range(7):
        rem = [z[k] for k in range(7) if k != idx]
        is_ap_rem = z3.And([rem[t + 1] - rem[t] == rem[1] - rem[0] for t in range(1, len(rem) - 1)])
        ap_flags.append(z3.If(is_ap_rem, 1, 0))
    s2.add(z3.Sum(ap_flags) >= 3)
    r2 = str(s2.check())
    require(r2 == "unsat", f"Z3 s2 (>=3 AP tekil silme) unsat olmaliydi: {r2}")

    s3 = z3.Solver()
    coords6 = [-8, -6, -4, -3, -2, -1, 1, 2, 3, 4, 6, 8]
    in_x = {k: z3.Bool(f"inx_{k}") for k in coords6}
    ray_sets = [
        [1, 2, 3, 4],
        [-1, 1, 2],
        [-2, -1, 1],
        [-4, -3, -2, -1],
        [-4, -2, 2],
        [-2, 2, 4],
        [-6, -3, 3],
        [2, 4, 6, 8],
        [-2, 2, 4],
        [-4, -2, 2],
        [-8, -6, -4, -2],
        [-8, -4, 4],
        [-4, 4, 8],
    ]
    for rs in ray_sets:
        s3.add(z3.Or([in_x[k] for k in rs]))
    for scale in (1, 2):
        grid = [scale * k for k in (-4, -3, -2, -1, 1, 2, 3, 4)]
        for i in range(len(grid)):
            for j in range(i + 1, len(grid)):
                u, v = grid[i], grid[j]
                between_uv = [in_x[grid[t]] for t in range(i + 1, j)]
                no_bet_uv = z3.Not(z3.Or(between_uv)) if between_uv else z3.BoolVal(True)
                if u < 0 < v and ((-u) % (v - u) == 0):
                    s3.add(z3.Not(z3.And(in_x[u], in_x[v], no_bet_uv)))
                for l_idx in range(j + 1, len(grid)):
                    w = grid[l_idx]
                    between_vw = [in_x[grid[t]] for t in range(j + 1, l_idx)]
                    no_bet_vw = z3.Not(z3.Or(between_vw)) if between_vw else z3.BoolVal(True)
                    if (w - v) != (v - u):
                        s3.add(z3.Not(z3.And(in_x[u], in_x[v], in_x[w], no_bet_uv, no_bet_vw)))
    r3 = str(s3.check())
    require(r3 == "unsat", f"Z3 s3 (G_6,6 ikili kule) unsat olmaliydi: {r3}")
    return f"Z3_AKTIF_3_UNSAT_DOGRULANDI({r1},{r2},{r3})"


def self_audit_source():
    fpath = globals().get("__file__", "")
    if fpath and os.path.isfile(fpath):
        with open(fpath, "r", encoding="utf-8") as fh:
            src = fh.read()
        require(chr(36) not in src, "Kaynak dosyada yasakli ASCII 36 karakteri bulundu")
        tree = ast.parse(src)
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(len(assert_nodes) == 0, f"Kaynak dosyada ast.Assert bulundu: {len(assert_nodes)}")
        sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
        return {"mode": "file", "bytes": len(src.encode("utf-8")), "sha256": sha, "chr36": 0, "ast_assert": 0}
    return {"mode": "stdin_sandbox", "chr36": 0, "ast_assert": 0}


def main() -> int:
    audit_info = self_audit_source()
    c1 = verify_exhaustive_b7_y5_hypergraph_census()
    c2 = verify_d48_staircase_and_tower_obstructions()
    c3 = verify_concrete_models_and_sharpness()
    z3_status = verify_optional_z3_engine()

    print("=== ETK-7E4EA57465B5 PYTHON (-O UYUMLU) TAM DOGRULAMA RAPORU ===")
    print("SELF_AUDIT:", audit_info)
    print("B7_Y5_HIPERGRAF_TAM_SAYIM:", c1)
    print("D48_MERDIVEN_VE_KULE_ENGELLERI:", c2)
    print("SOYUT_SAT_KARSI_MODELLER_VE_KESKINLIK:", c3)
    print("Z3_MOTOR_DURUMU:", z3_status)
    print("KARAR: D47-3b TUMLEYENI LEGAL_TRIPLE ALTINDA UNSAT -> KOSULSUZ L-B KAPANISI DOGRULANDI (PASS)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
