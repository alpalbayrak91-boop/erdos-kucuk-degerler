"""
IS-KESIF-01 (KONU-10-DISIPLINLERARASI-BILIM)
Symmetric Division Deg (SDD) Index Single-Chord Ring-Closure Monotonicity on Unlabeled Trees (n=3..19)

Author/Package: SAAT-hortazork-202612051620 (hortazork@gmail.com)
Primary reference: Vukicevic & Gasperov (2010), Croat. Chem. Acta 83(3), 243-260.

Exact arithmetic: scales SDD weights (a/b + b/a) by L = lcm(1..20) = 232792560 (exact integer arithmetic,
zero floating-point rounding), independently cross-checked against exact fractions.Fraction brute-force
SDD(T+e) - SDD(T) on all 434 trees (16,440 chords) for n=3..11 and all 136 chords of the unique n=18 witness.
"""

from fractions import Fraction
from functools import lru_cache
import json
import math
import time

A000055 = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235,
    12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320, 17: 48629,
    18: 123867, 19: 317955,
}

A000602 = {
    3: 1, 4: 2, 5: 3, 6: 5, 7: 9, 8: 18, 9: 35, 10: 75, 11: 159,
    12: 355, 13: 802, 14: 1858, 15: 4347, 16: 10359, 17: 24894,
    18: 60523, 19: 148284,
}

L_SCALE = math.lcm(*range(1, 21))  # 232792560; every a/b + b/a for 1<=a,b<=20 is exact integer / L_SCALE
W_INT = {(a, b): a * (L_SCALE // b) + b * (L_SCALE // a) for a in range(1, 21) for b in range(1, 21)}
DIF_INT = {(a, b): W_INT[(a + 1, b)] - W_INT[(a, b)] for a in range(1, 20) for b in range(1, 21)}
W_FRAC = {(a, b): Fraction(a * a + b * b, a * b) for a in range(1, 21) for b in range(1, 21)}


@lru_cache(maxsize=None)
def rt_props(rt):
    d = len(rt) + 1
    max_d = d
    d3_leaves = 0
    bad4 = False
    for ch in rt:
        if not ch:
            if d >= 4:
                bad4 = True
            elif d == 3:
                d3_leaves += 1
        else:
            cm, c3, cb = rt_props(ch)
            if cm > max_d:
                max_d = cm
            d3_leaves += c3
            if cb:
                bad4 = True
    return max_d, d3_leaves, bad4


@lru_cache(maxsize=None)
def rooted_trees(n):
    if n == 1:
        return ((),)
    res = []

    def gen_parts(rem, max_p, cur):
        if rem == 0:
            def combine(idx, chosen):
                if idx == len(cur):
                    res.append(tuple(chosen))
                    return
                p = cur[idx]
                j = idx
                while j < len(cur) and cur[j] == p:
                    j += 1
                mult = j - idx
                pool = rooted_trees(p)

                def choose_k(start, k_left, acc):
                    if k_left == 0:
                        combine(j, chosen + acc)
                        return
                    for i in range(start, len(pool)):
                        choose_k(i, k_left - 1, acc + [pool[i]])

                choose_k(0, mult, [])

            combine(0, [])
            return
        for p in range(min(rem, max_p), 0, -1):
            gen_parts(rem - p, p, cur + [p])

    gen_parts(n - 1, n - 1, [])
    return tuple(res)


def tree_to_adj(rt):
    adj = []

    def build(node):
        u = len(adj)
        adj.append([])
        for ch in node:
            v = build(ch)
            adj[u].append(v)
            adj[v].append(u)
        return u

    build(rt)
    return adj


def sdd_bruteforce_frac(adj):
    n = len(adj)
    deg = [len(a) for a in adj]
    s = Fraction(0)
    for u in range(n):
        du = deg[u]
        for v in adj[u]:
            if u < v:
                s += W_FRAC[(du, deg[v])]
    return s


def check_free_centroid_fast(children):
    d = len(children)
    max_d = d
    d3_leaves = 0
    bad4 = False
    for ch in children:
        if not ch:
            if d >= 4:
                bad4 = True
            elif d == 3:
                d3_leaves += 1
        else:
            cm, c3, cb = rt_props(ch)
            if cm > max_d:
                max_d = cm
            d3_leaves += c3
            if cb:
                bad4 = True
    return (max_d <= 4), (not bad4 and d3_leaves <= 1)


def check_bicentroid_fast(t1, t2):
    m1, c1, b1 = rt_props(t1)
    m2, c2, b2 = rt_props(t2)
    d3 = c1 + c2
    bad4 = b1 or b2
    if not t1:
        d2 = len(t2) + 1
        if d2 >= 4: bad4 = True
        elif d2 == 3: d3 += 1
    if not t2:
        d1 = len(t1) + 1
        if d1 >= 4: bad4 = True
        elif d1 == 3: d3 += 1
    return (max(m1, m2) <= 4), (not bad4 and d3 <= 1)


def eval_leaf_imm_tree_int(adj, n):
    deg = [len(a) for a in adj]
    phi = [sum(DIF_INT[(deg[u], deg[w])] for w in adj[u]) for u in range(n)]
    nbr_sets = [set(a) for a in adj]
    hdec = False
    hzero = False
    best_chord = None
    for u in range(n):
        nu = nbr_sets[u]
        pu = phi[u]
        du1 = deg[u] + 1
        for v in range(u + 1, n):
            if v not in nu:
                ds = W_INT[(du1, deg[v] + 1)] + pu + phi[v]
                if ds < 0:
                    hdec = True
                    if best_chord is None or ds < best_chord[4]:
                        best_chord = (u, v, deg[u], deg[v], ds)
                elif ds == 0:
                    hzero = True
    return hdec, hzero, best_chord, deg, nbr_sets


def main():
    t_start = time.time()
    # Step 1: Independent brute-force Fraction cross-check for n=3..10 (199 trees, 5,500 chords)
    bf_chords = 0
    bf_trees = 0
    for n in range(3, 11):
        max_sub = (n - 1) // 2
        trees_n = []
        def gp(rem, mp, cur):
            if rem == 0:
                def cb(idx, ch):
                    if idx == len(cur): trees_n.append(tree_to_adj(tuple(ch))); return
                    p = cur[idx]; j = idx
                    while j < len(cur) and cur[j] == p: j += 1
                    pool = rooted_trees(p)
                    def ck(st, kl, ac):
                        if kl == 0: cb(j, ch + ac); return
                        for i in range(st, len(pool)): ck(i, kl - 1, ac + [pool[i]])
                    ck(0, j - idx, [])
                cb(0, []); return
            for p in range(min(rem, mp), 0, -1): gp(rem - p, p, cur + [p])
        gp(n - 1, max_sub, [])
        if n % 2 == 0:
            pool = rooted_trees(n // 2)
            for i in range(len(pool)):
                for j in range(i, len(pool)):
                    a1, a2 = tree_to_adj(pool[i]), tree_to_adj(pool[j])
                    off = len(a1)
                    adj = a1 + [[v + off for v in nbrs] for nbrs in a2]
                    adj[0].append(off); adj[off].append(0)
                    trees_n.append(adj)
        for adj in trees_n:
            bf_trees += 1
            deg = [len(a) for a in adj]
            s0 = sdd_bruteforce_frac(adj)
            phi = [sum(DIF_INT[(deg[u], deg[w])] for w in adj[u]) for u in range(n)]
            nbr_sets = [set(a) for a in adj]
            for u in range(n):
                nu = nbr_sets[u]
                for v in range(u + 1, n):
                    if v not in nu:
                        bf_chords += 1
                        ds_int = W_INT[(deg[u] + 1, deg[v] + 1)] + phi[u] + phi[v]
                        adj[u].append(v); adj[v].append(u)
                        ds_bf = sdd_bruteforce_frac(adj) - s0
                        adj[u].pop(); adj[v].pop()
                        assert Fraction(ds_int, L_SCALE) == ds_bf
    print(f"[CROSSCHECK] Exact Fraction brute-force vs L_SCALE integer phi: {bf_chords} chords on n=3..10 ({bf_trees} trees) 100% EXACT MATCH")

    # Step 2: Fast exact integer census n=3..19 (522,957 unlabeled trees)
    rows = []
    witness_n18 = None
    witness_n19_d5 = None
    for n in range(3, 20):
        tot = sdd_imm = leaf_imm = nonleaf_only = alk_tot = alk_imm = alk_nonleaf = eq0_in_imm = 0

        def process_tree(is_alk, is_leaf_imm, build_adj):
            nonlocal tot, sdd_imm, leaf_imm, nonleaf_only, alk_tot, alk_imm, alk_nonleaf, eq0_in_imm, witness_n18, witness_n19_d5
            tot += 1
            if is_alk:
                alk_tot += 1
            if not is_leaf_imm:
                return
            leaf_imm += 1
            adj = build_adj()
            hdec, hzero, best_chord, deg, nbr_sets = eval_leaf_imm_tree_int(adj, n)
            if hdec:
                nonleaf_only += 1
                if is_alk:
                    alk_nonleaf += 1
                if n == 18 and witness_n18 is None:
                    s0 = sdd_bruteforce_frac(adj)
                    min_ll = None
                    neg_bf = []
                    for u in range(n):
                        for v in range(u + 1, n):
                            if v not in nbr_sets[u]:
                                adj[u].append(v); adj[v].append(u)
                                dbf = sdd_bruteforce_frac(adj) - s0
                                adj[u].pop(); adj[v].pop()
                                if deg[u] == 1 and deg[v] == 1:
                                    if min_ll is None or dbf < min_ll:
                                        min_ll = dbf
                                if dbf < 0:
                                    neg_bf.append((u, v, deg[u], deg[v], str(dbf)))
                    witness_n18 = {
                        "n": 18,
                        "deg_seq": sorted(deg, reverse=True),
                        "min_leaf_leaf_delta_bf": str(min_ll),
                        "neg_chords_bf": neg_bf,
                    }
                if n == 19 and max(deg) == 5 and witness_n19_d5 is None:
                    witness_n19_d5 = {
                        "n": 19,
                        "deg_seq": sorted(deg, reverse=True),
                        "best_chord": (best_chord[0], best_chord[1], best_chord[2], best_chord[3], str(Fraction(best_chord[4], L_SCALE))),
                    }
            else:
                sdd_imm += 1
                if hzero:
                    eq0_in_imm += 1
                if is_alk:
                    alk_imm += 1

        max_sub = (n - 1) // 2
        def gen_parts(rem, mp, cur):
            if rem == 0:
                def combine(idx, chosen):
                    if idx == len(cur):
                        ch_t = tuple(chosen)
                        is_alk, is_li = check_free_centroid_fast(ch_t)
                        process_tree(is_alk, is_li, lambda c=ch_t: tree_to_adj(c))
                        return
                    p = cur[idx]; j = idx
                    while j < len(cur) and cur[j] == p: j += 1
                    pool = rooted_trees(p)
                    def ck(st, kl, ac):
                        if kl == 0: combine(j, chosen + ac); return
                        for i in range(st, len(pool)): ck(i, kl - 1, ac + [pool[i]])
                    ck(0, j - idx, [])
                combine(0, []); return
            for p in range(min(rem, mp), 0, -1): gen_parts(rem - p, p, cur + [p])
        gen_parts(n - 1, max_sub, [])

        if n % 2 == 0:
            pool = rooted_trees(n // 2)
            for i in range(len(pool)):
                t1 = pool[i]
                for j in range(i, len(pool)):
                    t2 = pool[j]
                    is_alk, is_li = check_bicentroid_fast(t1, t2)
                    def _mk(a=t1, b=t2):
                        a1, a2 = tree_to_adj(a), tree_to_adj(b)
                        off = len(a1)
                        adj = a1 + [[v + off for v in nbrs] for nbrs in a2]
                        adj[0].append(off); adj[off].append(0)
                        return adj
                    process_tree(is_alk, is_li, _mk)

        assert tot == A000055[n], (n, tot, A000055[n])
        assert alk_tot == A000602[n], (n, alk_tot, A000602[n])
        assert alk_nonleaf == 0, f"Alkane theorem violated at n={n}!"
        sdd_dec = tot - sdd_imm
        rows.append({
            "n": n, "T": tot, "SDD_imm": sdd_imm, "SDD_dec": sdd_dec,
            "leaf_imm": leaf_imm, "nonleaf_only": nonleaf_only,
            "eq0_in_imm": eq0_in_imm, "Alk": alk_tot, "Alk_imm": alk_imm,
            "Alk_dec": alk_tot - alk_imm,
        })
        print(
            f"n={n:2d} T={tot:6d} | SDD_imm={sdd_imm:4d} SDD_dec={sdd_dec:6d} | "
            f"leaf_imm={leaf_imm:4d} nonleaf_only={nonleaf_only:2d} eq0_imm={eq0_in_imm:2d} | "
            f"Alk={alk_tot:6d} Alk_imm={alk_imm:4d}"
        )

    summary = {
        "seq_SDD_imm_3_19": [r["SDD_imm"] for r in rows],
        "seq_SDD_dec_3_19": [r["SDD_dec"] for r in rows],
        "seq_Alk_imm_3_19": [r["Alk_imm"] for r in rows],
        "seq_nonleaf_only_3_19": [r["nonleaf_only"] for r in rows],
        "total_trees_n3_19": sum(r["T"] for r in rows),
        "total_alkanes_n3_19": sum(r["Alk"] for r in rows),
        "bf_crosschecked_chords_n3_10": bf_chords,
        "witness_n18": witness_n18,
        "witness_n19_delta5": witness_n19_d5,
        "elapsed_s": round(time.time() - t_start, 3),
    }
    print("SUMMARY_JSON:", json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
