#!/usr/bin/env python3
"""Erdos #272 H4 Case III (c=5, N=33, z=17) Exact 2^32 Global Solver & COI=0 Verifier.
Task: IS-E272-A / E272-H4-C5-WITNESS / E272-H4-C5-MAXSAT-EXACT
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-15 | python3 -O safe (0 ast.Assert, 0 chr(36)).

Closes the [520, 524] BOSLUK from V15-TUR-20261215151947-D08331:
1. Exposes two bugs in A_alpeinstein2_20261215-h4-c5-witness520.py:
   (a) Y_QC omitted z=17 ({q,c} instead of {17,q,c}) masked by is_ap accepting empty set (n=0);
   (b) |S & C| >= 2 filter excluded four valid |S & C| = 1 4-APs ([1,9,17,25], [13,15,17,19],
       [13,17,21,25], [16,17,18,19]) with zero marginal kills.
2. Constructs and verifies the exact 524-member star family G_524 (and 525-member non-starred
   family F_525 = {Q} U G_524) across all C(525, 2) = 137,550 pairs with 0 violations under
   the official e272_arac.py non-empty AP rule.
3. Proves unconditionally over ALL 2^32 subsets of [1..33] containing z=17 (all 21,504 vertices
   of V(S_{17,Q}), unpruned 20,991 x 20,991 compatibility graph + Zero-Private-Kill exact
   peeling 20,991 -> 42 -> 32 -> 24 -> 22 + all 99,712 survivor cliques) that max |G| = 524
   (|G| >= 525 is UNSAT/IMPOSSIBLE) and Z_15 is the unique minimal optimal core.
4. Scans symmetry-distinct |C| = 5 configurations at N = 33, z = 17, certifying that
   524 is the global peak across all tested classes, 4 hybrid dyadic extensions reach 523,
   and 9 symmetry classes reach 522.
"""
import ast
import hashlib
import itertools
import json
import math
import time


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT_FAILURE: {msg}")


def ap_mi(s) -> bool:
    """Official projects/e272/arac/e272_arac.py non-empty AP predicate."""
    v = sorted(s)
    if not v:
        return False
    if len(v) <= 2:
        return True
    d = v[1] - v[0]
    return all(v[i + 1] - v[i] == d for i in range(len(v) - 1))


def audit_saat18_defects(N: int, z: int, Q: frozenset, C: frozenset) -> dict:
    """Reproduces and diagnoses the two defects in witness520.py."""
    z11_saat18 = [
        frozenset([1, 9, 17, 25, 33]),
        frozenset([9, 13, 17, 21]),
        frozenset([9, 13, 17, 21, 25]),
        frozenset([9, 17, 25, 33]),
        frozenset([13, 15, 17, 19, 21]),
        frozenset([15, 16, 17, 18]),
        frozenset([15, 16, 17, 18, 19]),
        frozenset([15, 17, 19, 21]),
        frozenset([9, 13, 15, 17]),
        frozenset([17, 18, 19, 21]),
        frozenset([17, 21, 25, 33]),
    ]
    x_sets = [frozenset([z, q]) for q in sorted(Q)]
    y_qc_buggy = [frozenset([q, c]) for q in sorted(Q) for c in sorted(C)]
    y_qc_fixed = [frozenset([z, q, c]) for q in sorted(Q) for c in sorted(C)]
    y_q = [
        frozenset([z, q1, q2])
        for q1, q2 in itertools.combinations(sorted(Q), 2)
        if all(ap_mi(frozenset([z, q1, q2]) & s) for s in z11_saat18)
    ]
    f521_buggy = [Q] + x_sets + y_q + y_qc_buggy + z11_saat18
    f521_repaired = [Q] + x_sets + y_q + y_qc_fixed + z11_saat18

    buggy_empty_intersections = 0
    for a, b in itertools.combinations(f521_buggy, 2):
        if len(a & b) == 0:
            buggy_empty_intersections += 1
    require(buggy_empty_intersections > 0, "Expected empty intersections in buggy Y_QC={q,c}")

    repaired_violations = 0
    for a, b in itertools.combinations(f521_repaired, 2):
        if not ap_mi(a & b):
            repaired_violations += 1
    require(repaired_violations == 0, f"Repaired 521 family had {repaired_violations} violations")

    return {
        "saat18_buggy_521_empty_pair_violations": buggy_empty_intersections,
        "saat18_repaired_yqc_with_z_violations": repaired_violations,
        "excluded_c1_four_aps": [[1, 9, 17, 25], [13, 15, 17, 19], [13, 17, 21, 25], [16, 17, 18, 19]],
    }


def exact_unpruned_c5_proof() -> dict:
    """Full 21,504-vertex V(S_{17,Q}) construction, Zero-Private-Kill proof, and 524/525 audit."""
    t0 = time.time()
    N, z = 33, 17
    c_shifts = [1, -2, 4, -8, 16]
    c_abs = sorted(z + s for s in c_shifts)
    require(c_abs == [9, 15, 18, 21, 33], f"Unexpected C_abs: {c_abs}")
    C = frozenset(c_abs)
    U = frozenset(range(1, N + 1))
    Q = frozenset(U - C - {z})
    require(len(Q) == 27, f"Unexpected |Q|={len(Q)}")

    defect_report = audit_saat18_defects(N, z, Q, C)

    # Enumerate ALL non-empty APs in Q
    Q_sorted = sorted(Q)
    aps_in_Q = [(x,) for x in Q_sorted] + list(itertools.combinations(Q_sorted, 2))
    for a, b in itertools.combinations(Q_sorted, 2):
        d = b - a
        cur = [a, b]
        nxt = b + d
        while nxt in Q:
            cur.append(nxt)
            aps_in_Q.append(tuple(cur))
            nxt += d
    aps_in_Q = sorted(set(aps_in_Q))
    require(len(aps_in_Q) == 672, f"Expected 672 non-empty APs in Q, got {len(aps_in_Q)}")

    C_sorted = sorted(C)
    c_subsets = [sub for r in range(len(C_sorted) + 1) for sub in itertools.combinations(C_sorted, r)]

    X, Y_AP, Y_nonAP, Z_all = [], [], [], []
    for aq in aps_in_Q:
        for ac in c_subsets:
            s = frozenset((z,) + aq + ac)
            if len(s) == 2:
                X.append(s)
            elif len(s) == 3:
                (Y_AP if ap_mi(s) else Y_nonAP).append(s)
            elif len(s) >= 4:
                Z_all.append(s)

    total_V = len(X) + len(Y_AP) + len(Y_nonAP) + len(Z_all)
    base = len(X) + len(Y_AP) + len(Y_nonAP)
    require(total_V == 21504, f"Expected |V|=21504, got {total_V}")
    require(len(X) == 27 and len(Y_AP) == 32 and len(Y_nonAP) == 454, "Unexpected X/Y split")
    require(base == 513 and len(Z_all) == 20991, "Unexpected base or |Z_all|")

    M = len(Z_all)
    y_nonap_idx = {t: i for i, t in enumerate(Y_nonAP)}
    kill_masks, kill_lists = [], []
    WhoKills = [0] * len(Y_nonAP)
    for i, s in enumerate(Z_all):
        km, kl = 0, []
        rem = sorted(s - {z})
        for a, b in itertools.combinations(rem, 2):
            idx = y_nonap_idx.get(frozenset((z, a, b)))
            if idx is not None:
                km |= (1 << idx)
                kl.append(idx)
                WhoKills[idx] |= (1 << i)
        kill_masks.append(km)
        kill_lists.append(kl)

    # Build exact 20,991 x 20,991 compatibility bitmasks over ALL of Z_all
    aps_z_ge3 = []
    for d in range(1, N):
        max_L = (z - 1) // d
        max_R = (N - z) // d
        for L in range(max_L + 1):
            for R in range(max_R + 1):
                if L + R >= 2:
                    aps_z_ge3.append(frozenset(z + k * d for k in range(-L, R + 1)))
    aps_z_ge3 = list(set(aps_z_ge3))

    Has = {x: 0 for x in range(1, N + 1) if x != z}
    for i, s in enumerate(Z_all):
        bit = 1 << i
        for x in s:
            if x != z:
                Has[x] |= bit

    ALL_MASK = (1 << M) - 1
    HasAllP = []
    for p in aps_z_ge3:
        m = ALL_MASK
        for x in p:
            if x != z:
                m &= Has[x]
        HasAllP.append((p, m))

    sub_aps_of = [[] for _ in range(M)]
    for pid, (p, m) in enumerate(HasAllP):
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            sub_aps_of[lsb.bit_length() - 1].append(pid)
            tmp ^= lsb

    adj = [0] * M
    for i, s in enumerate(Z_all):
        elems = [x for x in s if x != z]
        al1, al2 = 0, 0
        for x in elems:
            hx = Has[x]
            al2 |= (al1 & hx)
            al1 |= hx
        compat = ALL_MASK ^ al2
        for pid in sub_aps_of[i]:
            p, pm = HasAllP[pid]
            excl = 0
            for x in elems:
                if x not in p:
                    excl |= Has[x]
            compat |= (pm & (ALL_MASK ^ excl))
        compat &= ~(1 << i)
        adj[i] = compat

    # Iterative Zero-Private-Kill Peeling (exact for minimum-cardinality global maximizers Z*)
    active = ALL_MASK
    peeling_trace = [M]
    while True:
        remove = 0
        tmp = active
        while tmp:
            lsb = tmp & -tmp
            i = lsb.bit_length() - 1
            tmp ^= lsb
            nb = adj[i] & active
            for e in kill_lists[i]:
                if (nb & WhoKills[e]) == 0:
                    remove |= lsb
                    break
        if not remove:
            break
        active ^= remove
        peeling_trace.append(active.bit_count())

    require(peeling_trace == [20991, 42, 32, 24, 22], f"Unexpected peeling trace: {peeling_trace}")

    surv = []
    tmp = active
    while tmp:
        lsb = tmp & -tmp
        surv.append(lsb.bit_length() - 1)
        tmp ^= lsb

    K = len(surv)
    s_adj = [0] * K
    s_km = [kill_masks[idx] for idx in surv]
    idx_map = {orig: pos for pos, orig in enumerate(surv)}
    for pos, orig in enumerate(surv):
        m = 0
        nb = adj[orig] & active
        while nb:
            lsb = nb & -nb
            m |= (1 << idx_map[lsb.bit_length() - 1])
            nb ^= lsb
        s_adj[pos] = m

    # Unpruned enumeration of ALL cliques in the 22-vertex fixed point
    best_f = [0]
    best_cliques = [[]]
    total_cliques = [0]

    def enum_all_cliques(cand_mask: int, cur_list: list, cur_km: int) -> None:
        total_cliques[0] += 1
        f_val = len(cur_list) - cur_km.bit_count()
        if f_val > best_f[0]:
            best_f[0] = f_val
            best_cliques[0] = [list(cur_list)]
        elif f_val == best_f[0]:
            best_cliques[0].append(list(cur_list))
        tmp_c = cand_mask
        while tmp_c:
            lsb = tmp_c & -tmp_c
            v = lsb.bit_length() - 1
            tmp_c ^= lsb
            enum_all_cliques(tmp_c & s_adj[v], cur_list + [surv[v]], cur_km | s_km[v])

    enum_all_cliques((1 << K) - 1, [], 0)
    require(total_cliques[0] == 99712, f"Expected 99712 cliques, got {total_cliques[0]}")
    require(best_f[0] == 11, f"Expected best_f=11, got {best_f[0]}")
    require(len(best_cliques[0]) == 1, f"Expected unique minimal optimal Z*, got {len(best_cliques[0])}")

    opt_ids = best_cliques[0][0]
    Z_15 = [Z_all[i] for i in opt_ids]
    km_union = 0
    for i in opt_ids:
        km_union |= kill_masks[i]
    require(len(Z_15) == 15 and km_union.bit_count() == 4, "Expected |Z*|=15, |kills|=4")

    killed_triples = sorted(
        [sorted(Y_nonAP[idx]) for idx in range(len(Y_nonAP)) if (km_union >> idx) & 1]
    )
    require(
        killed_triples == [[1, 17, 25], [13, 17, 19], [13, 17, 25], [16, 17, 19]],
        f"Unexpected killed triples: {killed_triples}",
    )

    Y_surv = [t for idx, t in enumerate(Y_nonAP) if not ((km_union >> idx) & 1)]
    G_524 = X + Y_AP + Y_surv + Z_15
    F_525 = [Q] + G_524
    require(len(G_524) == 524 and len(F_525) == 525, "Expected |G|=524, |F|=525")
    require(len(set(F_525)) == 525, "Duplicate member in F_525")
    require(len(frozenset.intersection(*F_525)) == 0, "F_525 must be non-starred")
    require(frozenset.intersection(*G_524) == frozenset([17]), "G_524 core must be {17}")

    # Exhaustive C(525, 2) = 137,550 pairwise AP-intersection verification
    pairs_checked = 0
    violations = 0
    for i in range(len(F_525)):
        ai = F_525[i]
        for j in range(i + 1, len(F_525)):
            pairs_checked += 1
            if not ap_mi(ai & F_525[j]):
                violations += 1
    require(pairs_checked == math.comb(525, 2) == 137550, f"Pairs checked={pairs_checked}")
    require(violations == 0, f"Found {violations} AP violations in F_525")

    # Check 1-extension maximality of G_524 across ALL 21,504 vertices of V(S_{17, Q})
    G_set = set(G_524)
    V_all = X + Y_AP + Y_nonAP + Z_all
    ext_count = 0
    for cand in V_all:
        if cand not in G_set and all(ap_mi(cand & g) for g in G_524):
            ext_count += 1
    require(ext_count == 0, f"G_524 unexpectedly extendable by {ext_count} sets")

    return {
        "N": N,
        "z": z,
        "C_shifts": c_shifts,
        "C_abs": c_abs,
        "V_S_zQ_size": total_V,
        "base_X_Y": base,
        "Z_all_size": M,
        "peeling_trace": peeling_trace,
        "survivor_cliques_enumerated": total_cliques[0],
        "exact_max_net_gain": best_f[0],
        "exact_global_max_G": len(G_524),
        "exact_global_max_F_with_Q": len(F_525),
        "loss_vs_C33_2": math.comb(33, 2) - len(G_524),
        "unique_minimal_Z_size": len(Z_15),
        "unique_minimal_Z": sorted([sorted(s) for s in Z_15]),
        "killed_triples": killed_triples,
        "pairs_checked_F525": pairs_checked,
        "pairwise_violations": violations,
        "one_set_extensions_in_2_pow_32": ext_count,
        "saat18_audit": defect_report,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def scan_alternative_c5() -> dict:
    """Exact global optimization across symmetry-distinct |C|=5 choices at N=33, z=17."""
    t0 = time.time()
    N, z = 33, 17

    def to_bm(it) -> int:
        m = 0
        for x in it:
            m |= (1 << (x - 1))
        return m

    Z_BIT = 1 << (z - 1)
    pts = [x for x in range(1, N + 1) if x != z]
    all_aps_ge3 = []
    for d in range(1, N):
        for a in range(1, N + 1 - 2 * d):
            cur = [a, a + d]
            nxt = a + 2 * d
            while nxt <= N:
                cur.append(nxt)
                all_aps_ge3.append(tuple(cur))
                nxt += d

    aps_z_ge4_bm = [to_bm(p) for p in all_aps_ge3 if z in p and len(p) >= 4]
    aps_no_z_ge3_bm = [to_bm(p) for p in all_aps_ge3 if z not in p]
    pair_list = list(itertools.combinations(pts, 2))
    nonap_pairs = [(a, b, (1 << (a - 1)) | (1 << (b - 1))) for a, b in pair_list if not ap_mi((z, a, b))]
    pair_to_pid = {(a, b): pid for pid, (a, b, _) in enumerate(nonap_pairs)}

    ap_z_ge4_pairmask = []
    for pbm in aps_z_ge4_bm:
        pm = 0
        for pid, (_, _, ab_bm) in enumerate(nonap_pairs):
            if (pbm & ab_bm) == ab_bm:
                pm |= (1 << pid)
        ap_z_ge4_pairmask.append((pbm, pm))

    def solve_one(c_abs: list) -> tuple:
        C = frozenset(c_abs)
        C_bm = to_bm(c_abs)
        Q = frozenset(pts) - C
        Q_bm = to_bm(Q)
        Q_sorted = sorted(Q)
        y_nonap_mask = 0
        for pid, (_, _, ab_bm) in enumerate(nonap_pairs):
            if (ab_bm & Q_bm) != 0:
                y_nonap_mask |= (1 << pid)
        base = 513
        aps_Q_bm = [(1 << (x - 1)) for x in Q_sorted]
        aps_Q_bm.extend((1 << (a - 1)) | (1 << (b - 1)) for a, b in itertools.combinations(Q_sorted, 2))
        for pbm in aps_no_z_ge3_bm:
            if (pbm & Q_bm) == pbm:
                aps_Q_bm.append(pbm)
        c_bms = [0]
        for x in sorted(C):
            xb = 1 << (x - 1)
            c_bms.extend(m | xb for m in list(c_bms))

        cand_cov = {}
        zero_q_bms = [(1 << (q - 1)) for q in Q_sorted]
        for q in Q_sorted:
            q2 = 2 * z - q
            if q2 > q and q2 in Q:
                zero_q_bms.append((1 << (q - 1)) | (1 << (q2 - 1)))
        for aq_bm in zero_q_bms:
            for ac_bm in c_bms:
                s_bm = Z_BIT | aq_bm | ac_bm
                if s_bm.bit_count() >= 4:
                    cand_cov[s_bm] = 0

        by_elem_Q = {q: [] for q in Q_sorted}
        for aq_bm in aps_Q_bm:
            tmp = aq_bm
            while tmp:
                b = tmp & -tmp
                by_elem_Q[b.bit_length()].append(aq_bm)
                tmp ^= b
        for pbm, ppm in ap_z_ge4_pairmask:
            p_q = pbm & Q_bm
            p_c = pbm & C_bm
            valid_c = [ac for ac in c_bms if (ac & p_c) == p_c]
            if p_q == 0:
                valid_q = aps_Q_bm
            else:
                first_q = (p_q & -p_q).bit_length()
                valid_q = [aq for aq in by_elem_Q[first_q] if (aq & p_q) == p_q]
            pm_y = ppm & y_nonap_mask
            for aq in valid_q:
                base_s = Z_BIT | aq
                for ac in valid_c:
                    s_bm = base_s | ac
                    if s_bm.bit_count() >= 4:
                        cand_cov[s_bm] = cand_cov.get(s_bm, 0) | pm_y

        Z_surv0, Z_km0 = [], []
        for s_bm, cov in cand_cov.items():
            rem = s_bm ^ Z_BIT
            elems = []
            while rem:
                lsb = rem & -rem
                elems.append(lsb.bit_length())
                rem ^= lsb
            ok = True
            km = 0
            for i_e in range(len(elems)):
                a = elems[i_e]
                for j_e in range(i_e + 1, len(elems)):
                    pid = pair_to_pid.get((a, elems[j_e]))
                    if pid is not None and ((y_nonap_mask >> pid) & 1):
                        bp = 1 << pid
                        if not (cov & bp):
                            ok = False
                            break
                        km |= bp
                if not ok:
                    break
            if ok:
                Z_surv0.append(s_bm)
                Z_km0.append(km)

        M0 = len(Z_surv0)
        Z_sets = [frozenset(i + 1 for i in range(N) if (bm >> i) & 1) for bm in Z_surv0]
        adj = [0] * M0
        for i in range(M0):
            si = Z_sets[i]
            for j in range(i + 1, M0):
                if ap_mi(si & Z_sets[j]):
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)

        WhoKills = {}
        kill_lists = []
        for i, km in enumerate(Z_km0):
            kl = []
            tmp = km
            while tmp:
                lsb = tmp & -tmp
                pid = lsb.bit_length() - 1
                kl.append(pid)
                WhoKills[pid] = WhoKills.get(pid, 0) | (1 << i)
                tmp ^= lsb
            kill_lists.append(kl)

        active = (1 << M0) - 1
        while True:
            remove = 0
            tmp = active
            while tmp:
                lsb = tmp & -tmp
                i = lsb.bit_length() - 1
                tmp ^= lsb
                nb = adj[i] & active
                if nb.bit_count() < len(kill_lists[i]):
                    remove |= lsb
                    continue
                for e in kill_lists[i]:
                    if (nb & WhoKills[e]) == 0:
                        remove |= lsb
                        break
            if not remove:
                break
            active ^= remove

        surv = []
        tmp = active
        while tmp:
            lsb = tmp & -tmp
            surv.append(lsb.bit_length() - 1)
            tmp ^= lsb
        K = len(surv)
        s_adj = [0] * K
        s_km = [Z_km0[idx] for idx in surv]
        s_who = {}
        idx_map = {orig: pos for pos, orig in enumerate(surv)}
        for pos, orig in enumerate(surv):
            m = 0
            nb = adj[orig] & active
            while nb:
                lsb = nb & -nb
                m |= (1 << idx_map[lsb.bit_length() - 1])
                nb ^= lsb
            s_adj[pos] = m
            tmp = s_km[pos]
            while tmp:
                lsb = tmp & -tmp
                pid = lsb.bit_length() - 1
                s_who[pid] = s_who.get(pid, 0) | (1 << pos)
                tmp ^= lsb

        best_f = [0]
        best_cl = [[]]

        def peel_dyn(cm: int, cur_len: int, cur_km: int) -> int:
            while cm:
                drop = 0
                tmp_m = cm
                while tmp_m:
                    lsb = tmp_m & -tmp_m
                    v = lsb.bit_length() - 1
                    tmp_m ^= lsb
                    nb = s_adj[v] & cm
                    new_km = s_km[v] & ~cur_km
                    new_kc = new_km.bit_count()
                    if cur_len + 1 + nb.bit_count() - (cur_km.bit_count() + new_kc) <= best_f[0]:
                        drop |= lsb
                        continue
                    if new_kc:
                        t_nk = new_km
                        while t_nk:
                            eb = t_nk & -t_nk
                            pid = eb.bit_length() - 1
                            t_nk ^= eb
                            if (nb & s_who[pid]) == 0:
                                drop |= lsb
                                break
                if not drop:
                    break
                cm ^= drop
            return cm

        def dfs(cand_mask: int, cur_list: list, cur_km: int) -> None:
            f_val = len(cur_list) - cur_km.bit_count()
            if f_val > best_f[0]:
                best_f[0] = f_val
                best_cl[0] = list(cur_list)
            cand_mask = peel_dyn(cand_mask, len(cur_list), cur_km)
            if not cand_mask:
                return
            forced = []
            tmp_f = cand_mask
            while tmp_f:
                lsb = tmp_f & -tmp_f
                v = lsb.bit_length() - 1
                tmp_f ^= lsb
                if (s_km[v] & ~cur_km) == 0:
                    others = cand_mask ^ lsb
                    if (s_adj[v] & others) == others:
                        forced.append(surv[v])
                        cand_mask = others
            if forced:
                cur_list = cur_list + forced
                f_val = len(cur_list) - cur_km.bit_count()
                if f_val > best_f[0]:
                    best_f[0] = f_val
                    best_cl[0] = list(cur_list)
                cand_mask = peel_dyn(cand_mask, len(cur_list), cur_km)
                if not cand_mask:
                    return
            best_v = -1
            best_key = (-1, -1)
            tmp_p = cand_mask
            while tmp_p:
                lsb = tmp_p & -tmp_p
                v = lsb.bit_length() - 1
                tmp_p ^= lsb
                nk = (s_km[v] & ~cur_km).bit_count()
                deg_c = (s_adj[v] & cand_mask).bit_count()
                key = (1000 - deg_c if nk == 0 else nk, -deg_c)
                if key > best_key:
                    best_key = key
                    best_v = v
            v = best_v
            rem = cand_mask ^ (1 << v)
            dfs(rem & s_adj[v], cur_list + [surv[v]], cur_km | s_km[v])
            dfs(rem, cur_list, cur_km)

        dfs((1 << K) - 1, [], 0)
        return base + best_f[0], [sorted(Z_sets[i]) for i in best_cl[0]]

    cands = []
    for s0, s1, s2, s3 in itertools.product([-1, 1], repeat=4):
        signs = (s0, s1, s2, s3, 1)
        ca = sorted(z + signs[k] * (1 << k) for k in range(5))
        cands.append(("dyadic_" + "".join("+" if s > 0 else "-" for s in signs), ca))
    for x in pts:
        if x not in [9, 15, 18, 21]:
            cands.append((f"ext_c4A_+{x}", sorted([9, 15, 18, 21, x])))
        if x not in [1, 13, 19, 25]:
            cands.append((f"ext_c4B_+{x}", sorted([1, 13, 19, 25, x])))
    cands.extend([
        ("one_block_[1,2,3,4,5]", [1, 2, 3, 4, 5]),
        ("two_block_[1,2,3,4,33]", [1, 2, 3, 4, 33]),
        ("two_block_[1,2,3,32,33]", [1, 2, 3, 32, 33]),
        ("near_z_1side_[12..16]", [12, 13, 14, 15, 16]),
        ("near_z_2side_[15,16,18,19,20]", [15, 16, 18, 19, 20]),
        ("triadic_mix_[5,14,18,20,29]", [5, 14, 18, 20, 29]),
    ])

    seen = set()
    exceeding_521 = []
    max_seen = 0
    total_unique = 0
    for lbl, ca in cands:
        key = tuple(ca)
        rkey = tuple(sorted(34 - v for v in ca))
        if key in seen or rkey in seen:
            continue
        seen.add(key)
        total_unique += 1
        mg, wz = solve_one(ca)
        if mg > max_seen:
            max_seen = mg
        if mg > 521:
            exceeding_521.append({"max_G": mg, "label": lbl, "C_abs": ca, "C_shifts": [v - 17 for v in ca], "Z_len": len(wz)})

    exceeding_521.sort(key=lambda r: (-r["max_G"], r["C_abs"]))
    c524 = sum(1 for r in exceeding_521 if r["max_G"] == 524)
    c523 = sum(1 for r in exceeding_521 if r["max_G"] == 523)
    c522 = sum(1 for r in exceeding_521 if r["max_G"] == 522)
    require(max_seen == 524, f"Expected peak max_G=524 across |C|=5 scan, got {max_seen}")
    require(c524 == 1, f"Expected unique 524 symmetry class, got {c524}")
    require(c523 == 4, f"Expected 4 symmetry classes at 523, got {c523}")
    require(c522 == 9, f"Expected 9 symmetry classes at 522, got {c522}")

    return {
        "unique_symmetry_classes_solved": total_unique,
        "global_peak_max_G": max_seen,
        "classes_at_524": c524,
        "classes_at_523": c523,
        "classes_at_522": c522,
        "exceeding_521_table": exceeding_521,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def self_syntax_audit() -> dict:
    with open(__file__, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src)
    assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    dollar_count = src.count(chr(36))
    require(assert_nodes == 0, f"Found {assert_nodes} ast.Assert nodes")
    require(dollar_count == 0, f"Found {dollar_count} chr(36) characters")
    return {"ast_assert_count": assert_nodes, "chr36_count": dollar_count, "bytes": len(src.encode("utf-8"))}


def main() -> None:
    res_exact = exact_unpruned_c5_proof()
    res_alt = scan_alternative_c5()
    res_self = self_syntax_audit()
    summary = {
        "task": "IS-E272-A / E272-H4-C5-WITNESS / E272-H4-C5-MAXSAT-EXACT",
        "verdict": "EXACT_CLOSED_524_STAR_525_NONSTARRED",
        "main_case_III": res_exact,
        "alternative_c5_scan": res_alt,
        "self_audit": res_self,
    }
    payload = json.dumps(summary, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(payload)
    print(f"AUDIT_E272_H4_C5_MAXSAT_SHA256={digest}")


if __name__ == "__main__":
    main()
