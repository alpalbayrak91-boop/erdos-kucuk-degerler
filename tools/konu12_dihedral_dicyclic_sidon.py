#!/usr/bin/env python3
"""
Exact Babai-Sos (1985) Sidon Sets of the 1st and 2nd Kind in Dihedral (D_{2n}),
Dicyclic (Dic_m), and Cyclic (Z_{2n}) Groups.

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Run via: python3 tools/konu12_dihedral_dicyclic_sidon.py
"""
import json
import time


def dihedral_mul(n, x, y):
    """Multiply elements (a, i) = s^a r^i in D_{2n} (order 2n)."""
    a, i = x
    b, j = y
    if b == 0:
        return (a, (i + j) % n)
    return (a ^ 1, (j - i) % n)


def dihedral_inv(n, x):
    """Inverse of (a, i) = s^a r^i in D_{2n}."""
    a, i = x
    return (0, (-i) % n) if a == 0 else (1, i)


def dicyclic_mul(m, x, y):
    """Multiply elements (a, i) = s^a r^i in Dic_m (order 4m, s^2 = r^m)."""
    a, i = x
    b, j = y
    n = 2 * m
    if b == 0:
        return (a, (i + j) % n)
    if a == 0:
        return (1, (j - i) % n)
    return (0, (m + j - i) % n)


def dicyclic_inv(m, x):
    """Inverse of (a, i) = s^a r^i in Dic_m."""
    a, i = x
    n = 2 * m
    return (0, (-i) % n) if a == 0 else (1, (i + m) % n)


def build_op_table(elems, op_fn):
    idx = {e: i for i, e in enumerate(elems)}
    m = len(elems)
    return [[idx[op_fn(elems[i], elems[j])] for j in range(m)] for i in range(m)]


def is_valid_sidon_bruteforce(subset, tbl):
    """Independent O(|A|^4) Babai-Sos verifier: op(a,b)==op(c,d) => |{a,b,c,d}| <= 2."""
    for a in subset:
        for b in subset:
            v = tbl[a][b]
            for c in subset:
                for d in subset:
                    if tbl[c][d] == v and len({a, b, c, d}) > 2:
                        return False
    return True


def max_sidon_exact(tbl, force_zero=False, tbl2=None):
    """Exact branch-and-bound maximum Babai-Sos Sidon set solver."""
    m = len(tbl)
    diag1 = [0] * m
    off1 = [0] * m
    diag2 = [0] * m if tbl2 is not None else None
    off2 = [0] * m if tbl2 is not None else None
    best = [0]
    best_set = [[]]

    def can_add_one(u, cur_list, t, dm, om):
        v_uu = t[u][u]
        if om[v_uu] and not (om[v_uu] & (1 << u)):
            return False
        new_off = {}
        for a in cur_list:
            pm = (1 << u) | (1 << a)
            for v in (t[u][a], t[a][u]):
                if om[v]:
                    return False
                if dm[v] & ~pm:
                    return False
                prev = new_off.get(v)
                if prev is not None and prev != pm:
                    return False
                new_off[v] = pm
        return True

    def can_add(u, cur_list):
        if not can_add_one(u, cur_list, tbl, diag1, off1):
            return False
        if tbl2 is not None and not can_add_one(u, cur_list, tbl2, diag2, off2):
            return False
        return True

    def dfs(cands, cur_list):
        if len(cur_list) > best[0]:
            best[0] = len(cur_list)
            best_set[0] = list(cur_list)
        if len(cur_list) + len(cands) <= best[0]:
            return
        for idx_c, u in enumerate(cands):
            if len(cur_list) + (len(cands) - idx_c) <= best[0]:
                break
            v_uu1 = tbl[u][u]
            diag1[v_uu1] |= (1 << u)
            add1 = []
            for a in cur_list:
                pm = (1 << u) | (1 << a)
                for v in (tbl[u][a], tbl[a][u]):
                    if off1[v] == 0:
                        off1[v] = pm
                        add1.append(v)
            add2 = []
            if tbl2 is not None:
                v_uu2 = tbl2[u][u]
                diag2[v_uu2] |= (1 << u)
                for a in cur_list:
                    pm = (1 << u) | (1 << a)
                    for v in (tbl2[u][a], tbl2[a][u]):
                        if off2[v] == 0:
                            off2[v] = pm
                            add2.append(v)
            cur_list.append(u)
            next_cands = [w for w in cands[idx_c + 1:] if can_add(w, cur_list)]
            dfs(next_cands, cur_list)
            cur_list.pop()
            for v in add1:
                off1[v] = 0
            diag1[v_uu1] &= ~(1 << u)
            if tbl2 is not None:
                for v in add2:
                    off2[v] = 0
                diag2[v_uu2] &= ~(1 << u)

    if force_zero:
        diag1[tbl[0][0]] |= 1
        if tbl2 is not None:
            diag2[tbl2[0][0]] |= 1
        init_cands = [w for w in range(1, m) if can_add(w, [0])]
        dfs(init_cands, [0])
    else:
        dfs(list(range(m)), [])

    assert is_valid_sidon_bruteforce(best_set[0], tbl), "Bruteforce S1/S2 check failed"
    if tbl2 is not None:
        assert is_valid_sidon_bruteforce(best_set[0], tbl2), "Bruteforce S2 check failed"
    return best[0], best_set[0]


def compute_dihedral_sequences(max_n=22):
    phi_z, phi_d1, phi_d2 = [], [], []
    witnesses = {}
    for n in range(1, max_n + 1):
        z_elems = list(range(2 * n))
        tz = build_op_table(z_elems, lambda a, b, M=2 * n: (a + b) % M)
        az, _ = max_sidon_exact(tz, force_zero=True)

        d_elems = [(a, i) for a in (0, 1) for i in range(n)]
        t1 = build_op_table(d_elems, lambda x, y, N=n: dihedral_mul(N, x, y))
        t2 = build_op_table(d_elems, lambda x, y, N=n: dihedral_mul(N, x, dihedral_inv(N, y)))
        a1, s1 = max_sidon_exact(t1, force_zero=False)
        a2, s2 = max_sidon_exact(t2, force_zero=True)
        # Verify universal dihedral inclusion on optimal S1 witness
        assert is_valid_sidon_bruteforce(s1, t2)
        phi_z.append(az)
        phi_d1.append(a1)
        phi_d2.append(a2)
        if n in (5, 8, 9, 13, 18, 22):
            witnesses[f"D_{2*n}"] = {
                "Phi_Z": az,
                "Phi1": a1,
                "Phi2": a2,
                "S1_witness": [d_elems[i] for i in s1],
                "S2_witness": [d_elems[i] for i in s2],
            }
    return phi_z, phi_d1, phi_d2, witnesses


def compute_dicyclic_comparison(max_m=9):
    rows = []
    for m in range(1, max_m + 1):
        order = 4 * m
        q_elems = [(a, i) for a in (0, 1) for i in range(2 * m)]
        tq1 = build_op_table(q_elems, lambda x, y, MM=m: dicyclic_mul(MM, x, y))
        tq2 = build_op_table(q_elems, lambda x, y, MM=m: dicyclic_mul(MM, x, dicyclic_inv(MM, y)))
        aq1, sq1 = max_sidon_exact(tq1, force_zero=False)
        aq2, sq2 = max_sidon_exact(tq2, force_zero=True)
        aq12, _ = max_sidon_exact(tq1, force_zero=False, tbl2=tq2)
        rows.append({
            "m": m,
            "order": order,
            "Phi1_Dic": aq1,
            "Phi2_Dic": aq2,
            "Phi12_Dic": aq12,
        })
    return rows


def main():
    t0 = time.time()
    phi_z, phi_d1, phi_d2, witnesses = compute_dihedral_sequences(22)
    dic_rows = compute_dicyclic_comparison(9)
    out = {
        "n_range": [1, 22],
        "Phi_Z_2n": phi_z,
        "Phi1_D_2n": phi_d1,
        "Phi2_D_2n": phi_d2,
        "dicyclic_m1_9": dic_rows,
        "key_witnesses": witnesses,
        "elapsed_s": round(time.time() - t0, 3),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
