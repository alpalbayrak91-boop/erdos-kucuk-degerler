#!/usr/bin/env python3
"""
Erdos Problem 272 - KOL-3 / IS-E272-D Verification Suite (2026-12-12)
Two-Star Regime ({x, y} in F, Q_0 = [N] \ {x} in F):
  1. Exhaustive N = 3..12 verification of BOSLUK-D5a (Lemma D5a-1 exact bad-pair count,
     Theorem D5a-2 sharing dichotomy & N=7 threshold & consecutive-pair privacy,
     Theorem D5a-3 k_Pi(Z_non) = 0 under interval avoiders / Prop R,
     Theorem D5a-4 universal zero-cost of Z_xy cap Z_non).
  2. Dual-method exact verification of Two-Star + Q_0 families on N = 3..11:
     - Method A1: Pivoted bitmask Bron-Kerbosch ALL-maximal-clique census (N = 3..8) checking
       (star-star) m_y + k_Pi <= 1 + c_U + |Pi| across all rigid and thin cliques, psi_1
       injectivity, and E_miss 2-transversal duality.
     - Method A2: Single-Graph Tomita MCR coloring Branch-and-Bound over the full candidate
       graph G_x U F_y (N = 9..10).
     - Method B: Independent Dual Star-Transversal + Closed-Intersection MCR Branch-and-Bound
       (eliminating F_y and 2-sets analytically via P = cap F_y) on N = 3..11, cross-checked
       against Method A1 (N = 3..8) and Method A2 (N = 9..10).
  3. Structural BOSLUK-D5b thin-regime verification on N = 4..45 (|P| >= 2 universal
     AP-hull bound and |P| = 1 N in {10, 14} non-starred F_x != empty elimination).

Compliance: 0 ast.Assert statements (runs identically under python3 -O), 0 ASCII-36 bytes.
"""
import ast
import concurrent.futures
import os
import sys
import time
from math import comb, gcd


def fail(msg: str) -> None:
    sys.stderr.write("VERIFICATION_FAILED: " + msg + "\n")
    sys.exit(1)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def is_ap_mask(mask: int) -> bool:
    if mask == 0:
        return False
    if (mask & (mask - 1)) == 0:
        return True
    lsb = mask & -mask
    m2 = mask ^ lsb
    lsb2 = m2 & -m2
    if m2 == lsb2:
        return True
    p1 = lsb.bit_length() - 1
    p2 = lsb2.bit_length() - 1
    d = p2 - p1
    cur = p2
    rem = m2 ^ lsb2
    while rem:
        nx = rem & -rem
        p = nx.bit_length() - 1
        if p - cur != d:
            return False
        cur = p
        rem ^= nx
    return True


def is_thin_pts(pts) -> bool:
    if len(pts) <= 1:
        return True
    g = 0
    p0 = pts[0]
    for v in pts[1:]:
        g = gcd(g, v - p0)
    return g >= 2


# ============================================================================
# MODULE 1: Exhaustive N = 3..12 Verification of BOSLUK-D5a
# ============================================================================

def formula_bad_pair_count(x: int, pa: list) -> int:
    r = len(pa)
    u1 = pa[0]
    ur = pa[-1]
    da = pa[1] - pa[0]
    tot_pairs = comb(r, 2)
    diff2 = 2 * (x - u1)
    if diff2 % da != 0:
        return tot_pairs
    if (x - u1) % da != 0:
        m_odd = diff2 // da
        i_min = max(0, m_odd - (r - 1))
        i_max = min(r - 1, (m_odd - 1) // 2)
        good = max(0, i_max - i_min + 1) if m_odd >= 1 else 0
        return tot_pairs - good
    if x < u1:
        k = (u1 - x) // da
    else:
        k = (x - ur) // da
    good = max(0, (r + 1 - k) // 2)
    return tot_pairs - good


def verify_bosluk_d5a_up_to_12(max_n: int = 12) -> None:
    t0 = time.time()
    total_znon = 0
    total_sharing_pairs = 0
    first_sharing_n = None

    for N in range(3, max_n + 1):
        for x in range(N):
            if x > N - 1 - x:
                continue
            bx = 1 << x
            z_members = []
            z_pa = {}
            z_bad = {}
            z_is_ap = {}

            for u1 in range(N):
                if u1 == x:
                    continue
                for da in range(1, N):
                    cur = [u1]
                    nxt = u1 + da
                    while nxt < N:
                        if nxt == x:
                            break
                        cur.append(nxt)
                        if len(cur) >= 3:
                            pa_tuple = tuple(cur)
                            amask = bx
                            for u in pa_tuple:
                                amask |= (1 << u)
                            z_members.append(amask)
                            z_pa[amask] = pa_tuple
                            z_is_ap[amask] = is_ap_mask(amask)
                            bads = set()
                            for i in range(len(pa_tuple)):
                                for j in range(i + 1, len(pa_tuple)):
                                    u, v = pa_tuple[i], pa_tuple[j]
                                    tr = sorted((x, u, v))
                                    if tr[2] - tr[1] != tr[1] - tr[0]:
                                        bads.add((u, v))
                            z_bad[amask] = bads
                        nxt += da

            for amask in z_members:
                if z_is_ap[amask]:
                    continue
                total_znon += 1
                pa = list(z_pa[amask])
                r = len(pa)
                da = pa[1] - pa[0]
                bads = z_bad[amask]

                expected_bad = formula_bad_pair_count(x, pa)
                require(
                    len(bads) == expected_bad,
                    f"Lemma D5a-1 mismatch at N={N}, x={x}, P_A={pa}: got {len(bads)} vs {expected_bad}",
                )
                require(len(bads) >= 2, f"Lemma D5a-1 min bad pairs < 2 at N={N}")

                shared_union = set()
                for bmask in z_members:
                    if bmask == amask:
                        continue
                    if is_ap_mask(amask & bmask):
                        inter_bad = bads & z_bad[bmask]
                        if inter_bad:
                            shared_union |= inter_bad
                            total_sharing_pairs += 1
                            if first_sharing_n is None:
                                first_sharing_n = N

                priv = bads - shared_union

                if (x - pa[0]) % da != 0:
                    require(
                        len(shared_union) == 0,
                        f"Theorem D5a-2 Case 1 failed: off-grid shared bad pair at N={N}, x={x}, P_A={pa}",
                    )
                else:
                    if N <= 6:
                        require(
                            len(shared_union) == 0,
                            f"Theorem D5a-2 threshold failed: sharing occurred at N={N} <= 6",
                        )
                    for j in range(r - 1):
                        cp = (pa[j], pa[j + 1])
                        require(cp in bads, f"Consecutive pair not bad at N={N}, x={x}, P_A={pa}")
                        require(cp in priv, f"Consecutive pair not private at N={N}, x={x}, P_A={pa}")

                sides = []
                if x > 0:
                    sides.append((0, x - 1))
                if x < N - 1:
                    sides.append((x + 1, N - 1))
                all_i_pts = [u for u in range(N) if u != x]
                for side_l, side_r in sides:
                    if not any(side_l <= u <= side_r for u in pa):
                        continue
                    for h1 in range(side_l, side_r + 1):
                        for h2 in range(h1, side_r + 1):
                            pi_max = set()
                            has_av = False
                            for s in range(side_l, h1 + 1):
                                for t in range(h2, side_r + 1):
                                    if (t - s + 1) == N - 1:
                                        continue
                                    if any(s <= u <= t for u in pa):
                                        has_av = True
                                        comp = [u for u in all_i_pts if not (s <= u <= t)]
                                        for i1 in range(len(comp)):
                                            for i2 in range(i1 + 1, len(comp)):
                                                pi_max.add((comp[i1], comp[i2]))
                            if has_av:
                                require(
                                    len(priv - pi_max) >= 1,
                                    f"Theorem D5a-3 failed at N={N}, x={x}, P_A={pa}, H=[{h1},{h2}]",
                                )

                for y in pa:
                    has_y_priv = any((u == y or v == y) for (u, v) in priv)
                    require(
                        has_y_priv,
                        f"Theorem D5a-4 failed at N={N}, x={x}, y={y}, P_A={pa}",
                    )

    require(first_sharing_n == 7, f"Expected exact sharing threshold N=7, got {first_sharing_n}")
    dt = time.time() - t0
    print(
        f"[MOD-1 PASS] BOSLUK-D5a N=3..{max_n} exhaustive audit ({dt:.2f}s): "
        f"Z_non_checked={total_znon}, sharing_pairs={total_sharing_pairs}, exact_threshold_N={first_sharing_n}"
    )


# ============================================================================
# MODULE 2A: Method A1 (Bron-Kerbosch Census N=3..8) & Method A2 (Full-Graph MCR N=9..10)
# ============================================================================

def exact_k_pi_from_masks(x: int, N: int, z_list: list, pi_pairs: set, ap_ok: list) -> tuple:
    all_bad = {}
    ap_by_d = {}
    z_non = []
    for a in z_list:
        pts = [u for u in range(N) if (a >> u) & 1]
        pa = [u for u in pts if u != x]
        bads = set()
        for i in range(len(pa)):
            for j in range(i + 1, len(pa)):
                u, v = pa[i], pa[j]
                tr = sorted((x, u, v))
                if tr[2] - tr[1] != tr[1] - tr[0]:
                    bads.add((u, v))
        all_bad[a] = bads
        if ap_ok[a]:
            d = pts[1] - pts[0]
            ap_by_d.setdefault(d, []).append(a)
        else:
            z_non.append(a)

    k_ap = 0
    for d, members in ap_by_d.items():
        psd = set()
        for a in members:
            for (u, v) in all_bad[a]:
                if gcd(abs(u - x), abs(v - x)) == d:
                    psd.add((u, v))
        out_pi = len(psd - pi_pairs)
        if len(members) > out_pi:
            k_ap += (len(members) - out_pi)

    k_non = 0
    for a in z_non:
        others = set()
        for b in z_list:
            if b != a:
                others |= all_bad[b]
        priv = all_bad[a] - others
        require(len(priv) >= 1, "Empty private bad pair set encountered")
        if len(priv - pi_pairs) == 0:
            k_non += 1

    return k_ap, k_non


def run_method_a1_bk(N: int) -> dict:
    tot = 1 << N
    ap_ok = [is_ap_mask(m) for m in range(tot)]
    full_mask = tot - 1

    cliques_cnt = 0
    max_f = 0
    max_f_curved = 0
    rigid_cnt = 0
    thin_cnt = 0
    rigid_max_f = 0
    thin_max_f = 0
    rigid_max_ss = -999999
    thin_max_ss = -999999

    for x in range(N):
        if x > N - 1 - x:
            continue
        bx = 1 << x
        q0 = full_mask ^ bx
        for y in range(N):
            if y == x:
                continue
            if x == N - 1 - x and y > N - 1 - y:
                continue
            by = 1 << y
            bxy = bx | by

            cands = [
                m for m in range(1, tot)
                if m not in (bx, by, bxy, q0)
                and ((m & bx) or (m & by))
                and m.bit_count() >= 2
                and ap_ok[m & q0]
            ]
            nc = len(cands)
            adj = [0] * nc
            for i in range(nc):
                mi = cands[i]
                a = 0
                for j in range(nc):
                    if i != j and ap_ok[mi & cands[j]]:
                        a |= (1 << j)
                adj[i] = a

            fx_mask = 0
            for i, m in enumerate(cands):
                if (m & bx) and not (m & by):
                    fx_mask |= (1 << i)

            found = []

            def bk(R: int, P: int, X: int) -> None:
                if not ((R | P) & fx_mask):
                    return
                if P == 0 and X == 0:
                    if R & fx_mask:
                        found.append(R)
                    return
                PX = P | X
                best_u = -1
                best_deg = -1
                tmp = PX
                while tmp:
                    lsb = tmp & -tmp
                    u = lsb.bit_length() - 1
                    tmp ^= lsb
                    deg = (P & adj[u]).bit_count()
                    if deg > best_deg:
                        best_deg = deg
                        best_u = u
                todo = P & ~adj[best_u] if best_u >= 0 else P
                while todo:
                    lsb = todo & -todo
                    v = lsb.bit_length() - 1
                    todo ^= lsb
                    bk(R | lsb, P & adj[v], X & adj[v])
                    P ^= lsb
                    X |= lsb

            bk(0, (1 << nc) - 1, 0)

            for cl in found:
                cliques_cnt += 1
                fam = [bxy, q0]
                tmp = cl
                while tmp:
                    lsb = tmp & -tmp
                    idx = lsb.bit_length() - 1
                    tmp ^= lsb
                    fam.append(cands[idx])
                fsz = len(fam)
                if fsz > max_f:
                    max_f = fsz

                fy = [m for m in fam if not (m & bx)]
                for q in fy:
                    if q != q0:
                        require(bool(q & by) and ap_ok[q], f"Avoider not a y-AP at N={N}")

                z_list = [m for m in fam if (m & bx) and m.bit_count() >= 4]
                has_curv = any(not ap_ok[m] for m in z_list)
                if has_curv and fsz > max_f_curved:
                    max_f_curved = fsz

                my = len(fy)
                pmask = q0
                cu_mask = 0
                pi_pairs = set()
                for q in fy:
                    pmask &= q
                    cm = q0 ^ q
                    cu_mask |= cm
                    if cm.bit_count() >= 2:
                        pts = [u for u in range(N) if (cm >> u) & 1]
                        for i1 in range(len(pts)):
                            for i2 in range(i1 + 1, len(pts)):
                                pi_pairs.add((pts[i1], pts[i2]))

                c_u = cu_mask.bit_count()
                kap, knon = exact_k_pi_from_masks(x, N, z_list, pi_pairs, ap_ok)
                ss = (my + kap + knon) - (1 + c_u + len(pi_pairs))
                require(ss <= 0, f"(star-star) violated at N={N}: ss={ss}")
                require(fsz <= comb(N, 2) + 1, f"|F| bound violated at N={N}: {fsz}")

                if my >= 2:
                    p_pts = [u for u in range(N) if (pmask >> u) & 1]
                    if is_thin_pts(p_pts):
                        thin_cnt += 1
                        if fsz > thin_max_f:
                            thin_max_f = fsz
                        if ss > thin_max_ss:
                            thin_max_ss = ss
                        cu_pts = [u for u in range(N) if (cu_mask >> u) & 1]
                        emiss_cnt = comb(c_u, 2) - len(pi_pairs)
                        require(
                            (my - 1) + emiss_cnt + kap + knon <= comb(c_u + 1, 2),
                            f"Lemma D5b-2 identity violated at N={N}",
                        )
                        for i1 in range(len(cu_pts)):
                            for i2 in range(i1 + 1, len(cu_pts)):
                                pr = (cu_pts[i1], cu_pts[i2])
                                if pr not in pi_pairs:
                                    bpair = (1 << pr[0]) | (1 << pr[1])
                                    for q in fy:
                                        if q != q0:
                                            require(bool(q & bpair), "E_miss pair failed 2-transversal")
                    else:
                        rigid_cnt += 1
                        require(knon == 0, f"BOSLUK-D5a rigid k_non > 0 at N={N}")
                        if fsz > rigid_max_f:
                            rigid_max_f = fsz
                        if ss > rigid_max_ss:
                            rigid_max_ss = ss

    return {
        "N": N,
        "cliques": cliques_cnt,
        "max_f": max_f,
        "max_f_curved": max_f_curved,
        "rigid_cnt": rigid_cnt,
        "thin_cnt": thin_cnt,
        "rigid_max_f": rigid_max_f,
        "thin_max_f": thin_max_f,
        "rigid_max_ss": rigid_max_ss,
        "thin_max_ss": thin_max_ss,
    }


def _solve_pair_method_a2_fullgraph(args: tuple) -> tuple:
    """Method A2: Plain single-graph Tomita MCR over all candidates in G_x U F_y (no duality reduction)."""
    N, x, y = args
    tot = 1 << N
    ap_ok = [is_ap_mask(m) for m in range(tot)]
    full_mask = tot - 1
    bx = 1 << x
    by = 1 << y
    bxy = bx | by
    q0 = full_mask ^ bx

    cands = [
        m for m in range(1, tot)
        if m not in (bx, by, bxy, q0)
        and ((m & bx) or (m & by))
        and m.bit_count() >= 2
        and ap_ok[m & q0]
    ]
    nc = len(cands)
    adj = [0] * nc
    for i in range(nc):
        mi = cands[i]
        a = 0
        for j in range(nc):
            if i != j and ap_ok[mi & cands[j]]:
                a |= (1 << j)
        adj[i] = a

    fx_mask = 0
    curv_mask = 0
    for i, m in enumerate(cands):
        if (m & bx) and not (m & by):
            fx_mask |= (1 << i)
        if (m & bx) and m.bit_count() >= 4 and not ap_ok[m]:
            curv_mask |= (1 << i)

    def tomita_order(cand: int) -> tuple:
        ord_v = []
        col_v = []
        rem = cand
        cnum = 0
        while rem:
            cnum += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                ord_v.append(v)
                col_v.append(cnum)
                rem ^= lsb
                avail &= ~adj[v]
                avail ^= lsb
        return ord_v, col_v

    def solve_mode(need_curv: bool) -> int:
        best = [0]

        def dfs(cand: int, sz: int, has_fx: bool, hc: bool) -> None:
            changed = True
            while changed and cand:
                changed = False
                tmp = cand
                while tmp:
                    lsb = tmp & -tmp
                    tmp ^= lsb
                    v = lsb.bit_length() - 1
                    if ((cand ^ lsb) & ~adj[v]) == 0:
                        cand ^= lsb
                        sz += 1
                        if (fx_mask >> v) & 1:
                            has_fx = True
                        if (curv_mask >> v) & 1:
                            hc = True
                        changed = True
            if not has_fx and not (cand & fx_mask):
                return
            if need_curv and not hc and not (cand & curv_mask):
                return
            if has_fx and (not need_curv or hc):
                if 2 + sz > best[0]:
                    best[0] = 2 + sz
            if not cand or 2 + sz + cand.bit_count() <= best[0]:
                return
            ord_v, col_v = tomita_order(cand)
            cur_cand = cand
            for idx in range(len(ord_v) - 1, -1, -1):
                if 2 + sz + col_v[idx] <= best[0]:
                    break
                if not has_fx and not (cur_cand & fx_mask):
                    break
                if need_curv and not hc and not (cur_cand & curv_mask):
                    break
                v = ord_v[idx]
                cur_cand ^= (1 << v)
                dfs(
                    cur_cand & adj[v],
                    sz + 1,
                    has_fx or bool((fx_mask >> v) & 1),
                    hc or bool((curv_mask >> v) & 1),
                )

        dfs((1 << nc) - 1, 0, False, False)
        return best[0]

    return solve_mode(False), solve_mode(True)


def run_method_a2_fullgraph(N: int, use_pool: bool = True) -> dict:
    pairs = []
    for x in range(N):
        if x > N - 1 - x:
            continue
        for y in range(N):
            if y == x:
                continue
            if x == N - 1 - x and y > N - 1 - y:
                continue
            pairs.append((N, x, y))
    max_f = 0
    max_curv = 0
    if use_pool and len(pairs) > 4:
        workers = min(os.cpu_count() or 2, len(pairs), 12)
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            for bf, bc in ex.map(_solve_pair_method_a2_fullgraph, pairs):
                if bf > max_f:
                    max_f = bf
                if bc > max_curv:
                    max_curv = bc
    else:
        for pr in pairs:
            bf, bc = _solve_pair_method_a2_fullgraph(pr)
            if bf > max_f:
                max_f = bf
            if bc > max_curv:
                max_curv = bc
    return {"N": N, "max_f": max_f, "max_f_curved": max_curv}


# ============================================================================
# MODULE 2B: Method B — Independent Dual Star-Transversal + Closed-P MCR BnB
# ============================================================================

def _solve_pair_method_b(args: tuple) -> tuple:
    N, x, y = args
    tot = 1 << N
    ap_ok = [is_ap_mask(m) for m in range(tot)]
    full_mask = tot - 1
    bx = 1 << x
    by = 1 << y
    q0 = full_mask ^ bx
    i_no_xy = q0 ^ by

    fy_cands = [
        m for m in range(1, tot)
        if not (m & bx) and (m & by) and 2 <= m.bit_count() <= N - 2 and ap_ok[m]
    ]
    n_fy = len(fy_cands)
    all_fy_mask = (1 << n_fy) - 1

    n_lo = min(n_fy, 15)
    n_mid = min(max(0, n_fy - 15), 15)
    n_hi = max(0, n_fy - 30)

    lut_lo = [i_no_xy] * (1 << n_lo)
    for b in range(n_lo):
        m_q = fy_cands[b] & i_no_xy
        step = 1 << b
        for mask in range(step, 1 << n_lo, step << 1):
            for k in range(mask, mask + step):
                lut_lo[k] &= m_q

    lut_mid = [i_no_xy] * (1 << n_mid)
    for b in range(n_mid):
        m_q = fy_cands[15 + b] & i_no_xy
        step = 1 << b
        for mask in range(step, 1 << n_mid, step << 1):
            for k in range(mask, mask + step):
                lut_mid[k] &= m_q

    lut_hi = [i_no_xy] * (1 << n_hi)
    for b in range(n_hi):
        m_q = fy_cands[30 + b] & i_no_xy
        step = 1 << b
        for mask in range(step, 1 << n_hi, step << 1):
            for k in range(mask, mask + step):
                lut_hi[k] &= m_q

    mask_15 = (1 << 15) - 1

    def p_extra_count(fy_mask: int) -> int:
        inter = lut_lo[fy_mask & mask_15] & lut_mid[(fy_mask >> 15) & mask_15] & lut_hi[fy_mask >> 30]
        return inter.bit_count()

    gx3 = [
        m for m in range(1, tot)
        if (m & bx) and m.bit_count() >= 3 and ap_ok[m & q0]
    ]
    n_gx = len(gx3)
    adj = [0] * n_gx
    for i in range(n_gx):
        mi = gx3[i]
        a = 0
        for j in range(n_gx):
            if i != j and ap_ok[mi & gx3[j]]:
                a |= (1 << j)
        adj[i] = a

    hit_fy = [all_fy_mask] * n_gx
    fx3_mask = 0
    fxy3_mask = 0
    curv_mask = 0
    for i, m in enumerate(gx3):
        if m.bit_count() >= 4 and not ap_ok[m]:
            curv_mask |= (1 << i)
        if m & by:
            fxy3_mask |= (1 << i)
        else:
            fx3_mask |= (1 << i)
            pa = m ^ bx
            hm = 0
            for j, q in enumerate(fy_cands):
                if pa & q:
                    hm |= (1 << j)
            hit_fy[i] = hm

    def tomita_order(cand: int) -> tuple:
        ord_v = []
        col_v = []
        rem = cand
        cnum = 0
        while rem:
            cnum += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                ord_v.append(v)
                col_v.append(cnum)
                rem ^= lsb
                avail &= ~adj[v]
                avail ^= lsb
        return ord_v, col_v

    def max_clique_fxy_only(cand_init: int, need_curv: bool) -> int:
        best_c = [0 if not need_curv else -999999]

        def dfs(cand: int, sz: int, hc: bool) -> None:
            if need_curv and not hc and not (cand & curv_mask):
                return
            if (not need_curv or hc) and sz > best_c[0]:
                best_c[0] = sz
            if not cand or sz + cand.bit_count() <= best_c[0]:
                return
            ord_v, col_v = tomita_order(cand)
            cur_cand = cand
            for idx in range(len(ord_v) - 1, -1, -1):
                if sz + col_v[idx] <= best_c[0]:
                    break
                v = ord_v[idx]
                cur_cand ^= (1 << v)
                dfs(cur_cand & adj[v], sz + 1, hc or bool((curv_mask >> v) & 1))

        dfs(cand_init, 0, False)
        return best_c[0]

    max_fxy_clq = max_clique_fxy_only(fxy3_mask, False)
    max_fxy_curv_clq = max_clique_fxy_only(fxy3_mask, True)

    best_total = 0
    best_curved = 0

    if N - 2 >= 1:
        sz_q0_only = 2 + (N - 2) + max_fxy_clq
        if sz_q0_only > best_total:
            best_total = sz_q0_only
        if max_fxy_curv_clq >= 0:
            sz_c = 2 + (N - 2) + max_fxy_curv_clq
            if sz_c > best_curved:
                best_curved = sz_c

    p_to_fymask = {}
    for j, q in enumerate(fy_cands):
        q_rem = q & i_no_xy
        if q_rem == 0:
            continue
        new_entries = {q_rem: p_to_fymask.get(q_rem, 0) | (1 << j)}
        for pm, fm in list(p_to_fymask.items()):
            inter = pm & q_rem
            if inter:
                new_entries[inter] = new_entries.get(inter, p_to_fymask.get(inter, 0)) | fm | (1 << j)
        for pm, fm in new_entries.items():
            p_to_fymask[pm] = p_to_fymask.get(pm, 0) | fm

    closed_list = []
    for pm in p_to_fymask:
        fm = 0
        for j, q in enumerate(fy_cands):
            if (q & pm) == pm:
                fm |= (1 << j)
        p_cnt = pm.bit_count()
        fy_cnt = fm.bit_count()
        closed_list.append((fm, p_cnt))
        tot_sz = 2 + p_cnt + fy_cnt + max_fxy_clq
        if tot_sz > best_total:
            best_total = tot_sz
        if max_fxy_curv_clq >= 0:
            tot_c = 2 + p_cnt + fy_cnt + max_fxy_curv_clq
            if tot_c > best_curved:
                best_curved = tot_c

    def best_fy_plus_2sets(fy_avail: int) -> int:
        res = fy_avail.bit_count() + p_extra_count(fy_avail)
        if N - 2 > res:
            res = N - 2
        for fm, p_cnt in closed_list:
            val = (fy_avail & fm).bit_count() + p_cnt
            if val > res:
                res = val
        return res

    def run_bnb_fx3(need_curv: bool, init_best: int) -> int:
        best_val = [init_best]

        def dfs(cand: int, sz_gx3: int, has_fx3: bool, hc: bool, fy_avail: int) -> None:
            if not has_fx3 and not (cand & fx3_mask):
                return
            if need_curv and not hc and not (cand & curv_mask):
                return

            ub_fy2 = best_fy_plus_2sets(fy_avail)
            if has_fx3 and (not need_curv or hc):
                tot_now = 2 + sz_gx3 + ub_fy2
                if tot_now > best_val[0]:
                    best_val[0] = tot_now

            if not cand or 2 + sz_gx3 + cand.bit_count() + ub_fy2 <= best_val[0]:
                return

            if not has_fx3:
                fx_rem = cand & fx3_mask
                cur_cand = cand
                while fx_rem:
                    if 2 + sz_gx3 + cur_cand.bit_count() + ub_fy2 <= best_val[0]:
                        break
                    lsb = fx_rem & -fx_rem
                    v = lsb.bit_length() - 1
                    fx_rem ^= lsb
                    cur_cand ^= lsb
                    dfs(
                        cur_cand & adj[v],
                        sz_gx3 + 1,
                        True,
                        hc or bool((curv_mask >> v) & 1),
                        fy_avail & hit_fy[v],
                    )
                return

            ord_v, col_v = tomita_order(cand)
            cur_cand = cand
            for idx in range(len(ord_v) - 1, -1, -1):
                if 2 + sz_gx3 + col_v[idx] + ub_fy2 <= best_val[0]:
                    break
                v = ord_v[idx]
                cur_cand ^= (1 << v)
                dfs(
                    cur_cand & adj[v],
                    sz_gx3 + 1,
                    True,
                    hc or bool((curv_mask >> v) & 1),
                    fy_avail & hit_fy[v],
                )

        dfs((1 << n_gx) - 1, 0, False, False, all_fy_mask)
        return best_val[0]

    best_total = run_bnb_fx3(False, best_total)
    best_curved = run_bnb_fx3(True, best_curved)
    return best_total, best_curved


def run_method_b_duality(N: int, use_pool: bool = False) -> dict:
    pairs = []
    for x in range(N):
        if x > N - 1 - x:
            continue
        for y in range(N):
            if y == x:
                continue
            if x == N - 1 - x and y > N - 1 - y:
                continue
            pairs.append((N, x, y))

    max_f = 0
    max_curv = 0
    if use_pool and len(pairs) > 4:
        workers = min(os.cpu_count() or 2, len(pairs), 12)
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            for bf, bc in ex.map(_solve_pair_method_b, pairs):
                if bf > max_f:
                    max_f = bf
                if bc > max_curv:
                    max_curv = bc
    else:
        for pr in pairs:
            bf, bc = _solve_pair_method_b(pr)
            if bf > max_f:
                max_f = bf
            if bc > max_curv:
                max_curv = bc

    return {"N": N, "max_f": max_f, "max_f_curved": max_curv}


# ============================================================================
# MODULE 3: Structural BOSLUK-D5b Thin-Regime Bounds (N = 4..45)
# ============================================================================

def count_aps_containing_p_ge2(N: int, k: int, g: int, p1: int, p2: int, x: int) -> int:
    cnt = 0
    for d in range(1, g + 1):
        if g % d != 0:
            continue
        if p1 <= x <= p2 and (x - p1) % d == 0:
            continue
        l_max = (p1 - 1) // d
        if x < p1 and (p1 - x) % d == 0:
            l_max = (p1 - x) // d - 1
        r_max = (N - p2) // d
        if x > p2 and (x - p2) % d == 0:
            r_max = (x - p2) // d - 1
        c_d = (l_max + 1) * (r_max + 1)
        if (p2 - p1) // d + 1 + l_max + r_max == N - 1:
            c_d -= 1
        cnt += c_d
    return cnt


def count_all_y_aps_in_i(N: int, x: int, y: int) -> int:
    total = 0
    for d in range(1, N):
        l_max = (y - 1) // d
        if x < y and (y - x) % d == 0:
            l_max = (y - x) // d - 1
        r_max = (N - y) // d
        if x > y and (x - y) % d == 0:
            r_max = (x - y) // d - 1
        c_d = (l_max + 1) * (r_max + 1) - 1
        if l_max + r_max + 1 == N - 1:
            c_d -= 1
        total += c_d
    return total


def verify_bosluk_d5b_structural(max_n: int = 45) -> None:
    t0 = time.time()
    checked_p_ge2 = 0
    for N in range(4, max_n + 1):
        for k in range(2, (N + 1) // 2 + 1):
            rhs = comb(N - k, 2)
            for g in range(2, N):
                if (k - 1) * g >= N:
                    break
                for p1 in range(1, N - (k - 1) * g + 1):
                    for p2 in range(p1 + (k - 1) * g, N + 1, g):
                        cand_xs = []
                        if p1 > 1:
                            cand_xs.append(1)
                        if p2 < N:
                            cand_xs.append(N)
                        if p1 + 1 < p2:
                            cand_xs.append(p1 + 1)
                        for x in cand_xs:
                            checked_p_ge2 += 1
                            cnt = count_aps_containing_p_ge2(N, k, g, p1, p2, x)
                            require(
                                cnt <= rhs,
                                f"D5b |P|>=2 AP hull bound failed at N={N}, k={k}, g={g}, p1={p1}, p2={p2}, x={x}",
                            )

    starred_exceptions = []
    for N in range(4, max_n + 1):
        rhs = comb(N - 1, 2)
        mx = 0
        for x in range(1, N + 1):
            for y in range(1, N + 1):
                if x != y:
                    c = count_all_y_aps_in_i(N, x, y)
                    if c > mx:
                        mx = c
        if mx > rhs:
            starred_exceptions.append((N, mx, rhs))

    require(
        starred_exceptions == [(10, 37, 36), (14, 79, 78)],
        f"Unexpected starred y-AP exceptions: {starred_exceptions}",
    )

    for N in (10, 14):
        rhs = comb(N - 1, 2)
        max_nonstarred_qprime = 0
        for x in range(1, N + 1):
            i_set = set(range(1, N + 1)) - {x}
            for y in range(1, N + 1):
                if y == x:
                    continue
                y_aps = set()
                for d in range(1, N):
                    l_max = 0
                    while (y - (l_max + 1) * d) in i_set:
                        l_max += 1
                    r_max = 0
                    while (y + (r_max + 1) * d) in i_set:
                        r_max += 1
                    for l in range(l_max + 1):
                        for r in range(r_max + 1):
                            if l + r == 0:
                                continue
                            q = frozenset(y + s * d for s in range(-l, r + 1))
                            if len(q) <= N - 2:
                                y_aps.add(q)
                b_cands = set()
                for a in i_set:
                    if a == y:
                        continue
                    b_cands.add(frozenset((a,)))
                    for d in range(1, N):
                        cur = [a]
                        nxt = a + d
                        while nxt in i_set and nxt != y:
                            cur.append(nxt)
                            b_cands.add(frozenset(cur))
                            nxt += d
                for b_set in b_cands:
                    surv = sum(1 for q in y_aps if (q & b_set))
                    if surv > max_nonstarred_qprime:
                        max_nonstarred_qprime = surv
        require(
            max_nonstarred_qprime <= rhs,
            f"Non-starred F_x != empty bound failed at N={N}: {max_nonstarred_qprime} > {rhs}",
        )
        print(f"  [D5b N={N} F_x!=empty] starred_max={rhs+1} -> nonstarred_max_Qprime={max_nonstarred_qprime} <= C({N-1},2)={rhs}")

    dt = time.time() - t0
    print(
        f"[MOD-3 PASS] BOSLUK-D5b structural checks N=4..{max_n} ({dt:.2f}s): "
        f"|P|>=2 configs={checked_p_ge2}, starred_exceptions={starred_exceptions} (all closed under F_x!=empty)"
    )


def self_audit_ast_and_ascii36() -> None:
    path = os.path.abspath(__file__)
    with open(path, "rb") as f:
        raw = f.read()
    require(36 not in raw, "ASCII-36 byte detected in script")
    tree = ast.parse(raw.decode("utf-8"), filename=path)
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "ast.Assert statement detected in script")
    print(f"[SELF-AUDIT PASS] {os.path.basename(path)}: bytes={len(raw)}, ASCII-36=0, ast.Assert=0")


def main() -> None:
    t_start = time.time()
    self_audit_ast_and_ascii36()
    verify_bosluk_d5a_up_to_12(12)

    print("[MOD-2] Running dual-method exact Two-Star + Q_0 census (N=3..11)...")
    for n in range(3, 9):
        ta = time.time()
        ra = run_method_a1_bk(n)
        tb = time.time()
        rb = run_method_b_duality(n, use_pool=False)
        tc = time.time()
        require(ra["max_f"] == rb["max_f"], f"Method A1 vs B max_f mismatch at N={n}")
        require(ra["max_f_curved"] == rb["max_f_curved"], f"Method A1 vs B max_f_curved mismatch at N={n}")
        require(ra["max_f"] == comb(n, 2) + 1, f"Expected max_f = C(N,2)+1 at N={n}")
        if n >= 5:
            require(ra["max_f_curved"] == comb(n, 2), f"Expected max_f_curved = C(N,2) at N={n}")
        print(
            f"  N={n:2d}: cliques={ra['cliques']:6d} | A1(BK)==B(Dual) max_F={ra['max_f']:2d}/{comb(n,2)+1:2d}, "
            f"curved_max={ra['max_f_curved']:2d} | rigid={ra['rigid_cnt']:5d}(max={ra['rigid_max_f']:2d},ss={ra['rigid_max_ss']:2d}) "
            f"thin={ra['thin_cnt']:5d}(max={ra['thin_max_f']:2d},ss={ra['thin_max_ss']:2d}) "
            f"[{tb-ta:.2f}s / {tc-tb:.2f}s]"
        )

    for n in (9, 10):
        ta = time.time()
        ra2 = run_method_a2_fullgraph(n, use_pool=True)
        tb = time.time()
        rb = run_method_b_duality(n, use_pool=True)
        tc = time.time()
        require(ra2["max_f"] == rb["max_f"], f"Method A2 vs B max_f mismatch at N={n}")
        require(ra2["max_f_curved"] == rb["max_f_curved"], f"Method A2 vs B curved mismatch at N={n}")
        require(rb["max_f"] == comb(n, 2) + 1, f"Expected max_f = C(N,2)+1 at N={n}")
        require(rb["max_f_curved"] == comb(n, 2), f"Expected max_f_curved = C(N,2) at N={n}")
        print(
            f"  N={n:2d}: A2(FullGraph-MCR)==B(Dual-Transversal-MCR) max_F={rb['max_f']:2d}/{comb(n,2)+1:2d}, "
            f"curved_max={rb['max_f_curved']:2d} [{tb-ta:.2f}s / {tc-tb:.2f}s]"
        )

    tb11 = time.time()
    rb11 = run_method_b_duality(11, use_pool=True)
    dt11 = time.time() - tb11
    require(rb11["max_f"] == comb(11, 2) + 1, f"Expected max_f = 56 at N=11, got {rb11['max_f']}")
    require(rb11["max_f_curved"] == comb(11, 2), f"Expected max_f_curved = 55 at N=11, got {rb11['max_f_curved']}")
    print(
        f"  N=11: B(Dual-Transversal-MCR) max_F={rb11['max_f']:2d}/{comb(11,2)+1:2d}, "
        f"curved_max={rb11['max_f_curved']:2d} [{dt11:.2f}s]"
    )

    verify_bosluk_d5b_structural(45)
    print(f"ALL_D5AB_VERIFICATIONS_PASSED=True (total_elapsed={time.time()-t_start:.2f}s)")


if __name__ == "__main__":
    main()
