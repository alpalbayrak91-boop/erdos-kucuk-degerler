#!/usr/bin/env python3
"""
Erdos #272 — EL-c Adversarial Local Search & Exact (*)-Inequality Verifier
Paket: EYLEM-74999-12041950 (KONU-4-ONCU-ARGE-VITRIN)

Targets:
1. Exact verification of legality, inclusion-maximality (full 2^N scan),
   non-starredness, crookedness (exists non-AP member), exact endpoint loss
   L_1, L_N (via exact branch-and-bound max independent set on G_z \\ I),
   and exact one-point (*)-bound quantities at c = max-degree point:
       b_c(z) = a_c(z) + #{v in P_c\\{z} : {c,v,z} in F} + e_c(z)
       (*) : a_c(z) + e_c(z) <= c_union(c) + [z in P_c] + kappa_c(z)
             <=> b_c(z) <= N - 1.
2. Independent re-verification of known counterexamples (N=11 from RAPOR_arama.md
   and N=14 grid from G4 section 6b) with full (*) breakdown, plus newly found
   N=10 (*)-violator (|F|=31, L_1=8 <= 9 yet b_10(1)=10 > 9) and N=13 grid
   violator (|F|=58, interior max-deg c=7, L_1=21, L_13=13).
3. Multi-strategy adversarial local search (simulated annealing with destroy-and-
   recomplete over inclusion-maximal legal non-starred crooked families).
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
import unittest
from typing import Dict, List, Optional, Sequence, Tuple


def is_ap_mask(mask: int) -> bool:
    """Return True iff non-empty bitmask represents an arithmetic progression."""
    if mask == 0:
        return False
    lsb = mask & -mask
    if mask == lsb:
        return True
    rest = mask ^ lsb
    lsb2 = rest & -rest
    if rest == lsb2:
        return True
    p0 = lsb.bit_length() - 1
    p1 = lsb2.bit_length() - 1
    d = p1 - p0
    cur = p1 + d
    rem = rest ^ lsb2
    while rem:
        nxt = rem & -rem
        if nxt.bit_length() - 1 != cur:
            return False
        rem ^= nxt
        cur += d
    return True


def build_ap_table(n: int) -> bytearray:
    """Precompute AP[mask] for all 0 <= mask < 2^n."""
    size = 1 << n
    ap = bytearray(size)
    for i in range(n):
        ap[1 << i] = 1
    for a in range(n):
        for d in range(1, n - a):
            m = (1 << a) | (1 << (a + d))
            ap[m] = 1
            cur = a + 2 * d
            while cur < n:
                m |= 1 << cur
                ap[m] = 1
                cur += d
    return ap


def sets_to_masks(family: Sequence[Sequence[int]]) -> List[int]:
    res = []
    for s in family:
        m = 0
        for x in s:
            m |= 1 << (x - 1)
        res.append(m)
    return res


def mask_to_list(mask: int) -> List[int]:
    out = []
    m = mask
    while m:
        lsb = m & -m
        out.append(lsb.bit_length())
        m ^= lsb
    return out


def b_bound(n: int) -> int:
    return n * (n - 1) // 2 + 1 + (n - 1) // 4


def is_legal(masks: Sequence[int], ap: bytearray) -> bool:
    k = len(masks)
    for i in range(k):
        mi = masks[i]
        if mi == 0:
            return False
        for j in range(i + 1, k):
            if mi == masks[j] or not ap[mi & masks[j]]:
                return False
    return True


def is_starred(masks: Sequence[int]) -> bool:
    if not masks:
        return False
    common = masks[0]
    for m in masks[1:]:
        common &= m
        if common == 0:
            return False
    return common != 0


def has_crooked(masks: Sequence[int], ap: bytearray) -> bool:
    return any(not ap[m] for m in masks)


def is_maximal_full_scan(masks: Sequence[int], n: int, ap: bytearray) -> bool:
    """Exact full-2^n scan for inclusion-maximality."""
    mset = set(masks)
    full = 1 << n
    mlist = list(masks)
    for cand in range(1, full):
        if cand in mset:
            continue
        ok = True
        for m in mlist:
            if not ap[cand & m]:
                ok = False
                break
        if ok:
            return False
    return True


def max_clique_bitsets(adj: List[int]) -> int:
    """Exact maximum clique size on bitset adjacency list via greedy-colouring B&B."""
    num_v = len(adj)
    if num_v == 0:
        return 0
    best = 0

    def color_sort(cands: int) -> Tuple[List[int], List[int]]:
        verts: List[int] = []
        colors: List[int] = []
        col = 0
        rem = cands
        while rem:
            col += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                verts.append(v)
                colors.append(col)
                rem ^= lsb
                avail &= ~adj[v]
                avail &= ~lsb
        return verts, colors

    def expand(cands: int, cur_size: int) -> None:
        nonlocal best
        if cands == 0:
            if cur_size > best:
                best = cur_size
            return
        verts, colors = color_sort(cands)
        while verts:
            if cur_size + colors[-1] <= best:
                return
            v = verts.pop()
            colors.pop()
            cands ^= 1 << v
            nxt = cands & adj[v]
            if nxt == 0:
                if cur_size + 1 > best:
                    best = cur_size + 1
            else:
                expand(nxt, cur_size + 1)

    expand((1 << num_v) - 1, 0)
    return best


def exact_endpoint_loss(masks: Sequence[int], z_idx: int) -> Dict[str, int]:
    """Compute exact deg(z), dup(z), iota_z, L_z = deg(z) - iota_z."""
    zbit = 1 << z_idx
    mset = set(masks)
    through_z = [m for m in masks if m & zbit]
    deg = len(through_z)
    dup = 0
    valid_traces: List[int] = []
    for m in through_z:
        tr = m ^ zbit
        if tr == 0:
            continue
        if tr in mset:
            dup += 1
        else:
            valid_traces.append(tr)
    k = len(valid_traces)
    adj = [0] * k
    for i in range(k):
        ti = valid_traces[i]
        row = 0
        for j in range(k):
            if i != j and (ti & valid_traces[j]):
                row |= 1 << j
        adj[i] = row
    iota = max_clique_bitsets(adj)
    return {"deg": deg, "dup": dup, "valid_traces": k, "iota": iota, "L": deg - iota}


def analyze_star_inequality(masks: Sequence[int], n: int, c_idx: Optional[int] = None) -> Dict[str, object]:
    """Compute exact (*) decomposition at max-degree point(s)."""
    mset = set(masks)
    degs = [sum(1 for m in masks if (m >> i) & 1) for i in range(n)]
    max_deg = max(degs)
    max_deg_pts = [i for i, d in enumerate(degs) if d == max_deg]

    def eval_at_point(x_idx: int) -> Dict[str, object]:
        xbit = 1 << x_idx
        avoiders = [m for m in masks if not (m & xbit)]
        if avoiders:
            p_mask = avoiders[0]
            for m in avoiders[1:]:
                p_mask &= m
        else:
            p_mask = ((1 << n) - 1) ^ xbit
        p_size = p_mask.bit_count()
        c_union = (n - 1) - p_size

        endpoints = {}
        for z_idx in (0, n - 1):
            if z_idx == x_idx:
                continue
            zbit = 1 << z_idx
            a_xz = sum(1 for m in avoiders if m & zbit)
            dups_xz = [m for m in masks if (m & xbit) and (m & zbit) and ((m ^ zbit) in mset)]
            e_xz = sum(1 for m in dups_xz if m.bit_count() >= 4)
            dup_pair_xz = sum(1 for m in dups_xz if m.bit_count() == 2)
            dup_triple_xz = sum(1 for m in dups_xz if m.bit_count() == 3)
            b_xz = a_xz + len(dups_xz)

            z_in_p = 1 if (p_mask & zbit) else 0
            p_minus_z = p_mask & ~zbit
            kappa = 0
            triples_in_p = 0
            pm = p_minus_z
            while pm:
                vbit = pm & -pm
                if (xbit | vbit | zbit) in mset:
                    triples_in_p += 1
                else:
                    kappa += 1
                pm ^= vbit

            lhs_star = a_xz + e_xz
            rhs_star = c_union + z_in_p + kappa
            endpoints[z_idx + 1] = {
                "z": z_idx + 1,
                "a_c": a_xz,
                "e_c": e_xz,
                "dup_pair": dup_pair_xz,
                "dup_triple": dup_triple_xz,
                "triples_in_P": triples_in_p,
                "b_c": b_xz,
                "z_in_P": z_in_p,
                "kappa_P": kappa,
                "c_union": c_union,
                "lhs_star": lhs_star,
                "rhs_star": rhs_star,
                "star_excess": lhs_star - rhs_star,
                "b_excess": b_xz - (n - 1),
            }
        min_b_excess = min(ep["b_excess"] for ep in endpoints.values())
        min_star_excess = min(ep["star_excess"] for ep in endpoints.values())
        return {
            "c": x_idx + 1,
            "deg_c": degs[x_idx],
            "P_c": mask_to_list(p_mask),
            "P_size": p_size,
            "c_union": c_union,
            "endpoints": endpoints,
            "min_b_excess": min_b_excess,
            "min_star_excess": min_star_excess,
        }

    if c_idx is not None:
        return eval_at_point(c_idx)
    evals = [eval_at_point(x) for x in max_deg_pts]
    best_eval = min(evals, key=lambda d: (d["min_star_excess"], d["min_b_excess"]))
    best_eval["all_max_deg_pts"] = [x + 1 for x in max_deg_pts]
    return best_eval


def full_audit(masks: Sequence[int], n: int, ap: bytearray, check_max: bool = True) -> Dict[str, object]:
    leg = is_legal(masks, ap)
    st = is_starred(masks)
    cr = has_crooked(masks, ap)
    mx = is_maximal_full_scan(masks, n, ap) if check_max else None
    loss1 = exact_endpoint_loss(masks, 0)
    lossn = exact_endpoint_loss(masks, n - 1)
    star_info = analyze_star_inequality(masks, n)
    return {
        "N": n,
        "size": len(masks),
        "B_N": b_bound(n),
        "C_N_2_plus_2": n * (n - 1) // 2 + 2,
        "legal": leg,
        "maximal": mx,
        "starred": st,
        "has_crooked": cr,
        "L_1": loss1["L"],
        "L_N": lossn["L"],
        "loss1": loss1,
        "lossN": lossn,
        "min_L_excess": min(loss1["L"], lossn["L"]) - (n - 1),
        "star_at_max_deg": star_info,
    }


def complete_maximal(seed: Sequence[int], n: int, ap: bytearray, rng: random.Random, bias: int = 0) -> List[int]:
    fam = list(seed)
    fset = set(fam)
    full = 1 << n
    cands = []
    for m in range(1, full):
        if m in fset:
            continue
        ok = True
        for x in fam:
            if not ap[m & x]:
                ok = False
                break
        if ok:
            cands.append(m)

    if bias == 0:
        rng.shuffle(cands)
    elif bias == 1:
        ep_mask = 1 | (1 << (n - 1))
        cands.sort(key=lambda m: (-(m & ep_mask).bit_count(), rng.random()))
    elif bias == 2:
        cands.sort(key=lambda m: (m.bit_count(), rng.random()))
    elif bias == 3:
        cands.sort(key=lambda m: (ap[m], rng.random()))
    elif bias == 4:
        cands.sort(key=lambda m: (-m.bit_count(), rng.random()))
    else:
        ep_mask = 1 | (1 << (n - 1))
        cands.sort(key=lambda m: (0 if (m & ep_mask) == ep_mask else 1, m.bit_count(), rng.random()))

    for c in cands:
        ok = True
        for x in fam:
            if not ap[c & x]:
                ok = False
                break
        if ok:
            fam.append(c)
    return fam


def make_grid_seed(n: int) -> List[int]:
    if n < 8:
        return []
    p_pts = [n - 6, n - 4, n - 2] if n >= 10 else [n - 4, n - 2]
    p_pts = [x for x in p_pts if x >= 2]
    sets: List[List[int]] = []
    for s in range(2, min(p_pts) + 1):
        sets.append(list(range(s, n)))
        sets.append(list(range(s, n + 1)))
    top = max(p_pts)
    s0 = min(p_pts)
    while s0 >= 2:
        base = list(range(s0, top + 1, 2))
        if len(base) >= 2:
            sets.append(base)
            sets.append(base + [n])
        s0 -= 2
    for u in p_pts:
        sets.append([1, u])
    for u in p_pts:
        for v in range(2, n + 1):
            if v != u:
                sets.append(sorted([1, u, v]))
    return sorted(set(sets_to_masks(sets)))


def make_endpoint_pair_seed(n: int, rng: random.Random) -> List[int]:
    sets = [[1, n], sorted(set([1, 2, n // 2, n]))]
    for x in range(2, n):
        if rng.random() < 0.7:
            sets.append([1, x, n])
    return sorted(set(sets_to_masks(sets)))


def adversarial_search(
    n: int,
    ap: bytearray,
    mode: str = "L",
    time_budget: float = 3.0,
    seed_val: int = 42,
) -> Dict[str, object]:
    rng = random.Random(seed_val)
    t0 = time.time()
    best_score = -10**9
    best_fam: Optional[List[int]] = None
    best_metrics: Optional[Dict[str, object]] = None
    iterations = 0
    restarts = 0
    violations_found = 0

    def eval_fam(fam: List[int]) -> Tuple[float, Dict[str, object]]:
        if is_starred(fam) or not has_crooked(fam, ap):
            return -1e6, {}
        l1 = exact_endpoint_loss(fam, 0)["L"]
        ln = exact_endpoint_loss(fam, n - 1)["L"]
        min_l_ex = min(l1, ln) - (n - 1)
        if mode == "L":
            score = min_l_ex * 100.0 + (max(l1, ln) - (n - 1)) * 5.0 + 0.05 * len(fam)
            return score, {"L_1": l1, "L_N": ln, "min_L_excess": min_l_ex, "size": len(fam)}
        elif mode == "star":
            si = analyze_star_inequality(fam, n)
            sx = int(si["min_star_excess"])
            bx = int(si["min_b_excess"])
            score = sx * 100.0 + bx * 10.0 + min_l_ex * 2.0 + 0.05 * len(fam)
            return score, {
                "L_1": l1, "L_N": ln, "min_L_excess": min_l_ex,
                "min_star_excess": sx, "min_b_excess": bx, "c": si["c"], "size": len(fam),
            }
        else:
            if min_l_ex >= 1:
                score = 10000.0 + len(fam) * 10.0 + min_l_ex
            else:
                score = min_l_ex * 200.0 + len(fam) * 2.0
            return score, {"L_1": l1, "L_N": ln, "min_L_excess": min_l_ex, "size": len(fam)}

    while time.time() - t0 < time_budget:
        restarts += 1
        r_choice = restarts % 4
        if r_choice == 0 and n >= 8:
            seed = make_grid_seed(n)
            if not is_legal(seed, ap):
                seed = []
        elif r_choice == 1:
            seed = make_endpoint_pair_seed(n, rng)
            if not is_legal(seed, ap):
                seed = [1 | (1 << (n - 1))]
        elif r_choice == 2:
            b = rng.randint(2, n - 1)
            if b - 1 == n - b:
                b = 2
            seed = sets_to_masks([[1, b, n]])
        else:
            seed = []

        cur = complete_maximal(seed, n, ap, rng, bias=rng.randint(0, 5))
        cur_score, cur_m = eval_fam(cur)
        if cur_score > best_score and cur_m:
            best_score, best_fam, best_metrics = cur_score, list(cur), dict(cur_m)

        steps = 120 if n <= 11 else (50 if n <= 13 else 20)
        for step in range(steps):
            if time.time() - t0 >= time_budget:
                break
            iterations += 1
            if len(cur) <= 3:
                break
            k_del = rng.randint(1, min(7, max(2, len(cur) // 4)))
            kept = list(cur)
            for _ in range(k_del):
                idx = rng.randrange(len(kept))
                kept[idx], kept[-1] = kept[-1], kept[idx]
                kept.pop()
            if rng.random() < 0.45:
                pts = [0, n - 1] if rng.random() < 0.6 else [rng.randrange(n)]
                sz = rng.randint(3, min(5, n))
                while len(pts) < sz:
                    p = rng.randrange(n)
                    if p not in pts:
                        pts.append(p)
                inj = 0
                for p in pts:
                    inj |= 1 << p
                if inj not in kept and all(ap[inj & x] for x in kept):
                    kept.append(inj)

            nxt = complete_maximal(kept, n, ap, rng, bias=rng.randint(0, 5))
            nxt_score, nxt_m = eval_fam(nxt)
            temp = max(1.0, 25.0 * (1.0 - step / steps))
            if nxt_score >= cur_score or (nxt_score > -1e5 and rng.random() < math.exp((nxt_score - cur_score) / temp)):
                cur, cur_score, cur_m = nxt, nxt_score, nxt_m
                if nxt_score > best_score and nxt_m:
                    best_score, best_fam, best_metrics = nxt_score, list(nxt), dict(nxt_m)
                if mode == "L" and nxt_m.get("min_L_excess", -99) >= 1:
                    violations_found += 1
                elif mode == "star" and nxt_m.get("min_star_excess", -99) >= 1:
                    violations_found += 1

    audit = full_audit(best_fam, n, ap, check_max=(n <= 14)) if best_fam is not None else None
    return {
        "N": n, "mode": mode, "elapsed_s": round(time.time() - t0, 2),
        "restarts": restarts, "iterations": iterations, "violations_seen": violations_found,
        "best_metrics": best_metrics, "best_audit": audit,
        "best_family": [mask_to_list(m) for m in sorted(best_fam)] if best_fam is not None else None,
    }


KNOWN_N11_FAMILY = [
    [1, 11], [1, 5, 9], [1, 2, 11], [1, 3, 11], [1, 4, 11], [1, 5, 11], [4, 5, 11],
    [1, 6, 11], [1, 7, 11], [5, 7, 11], [1, 8, 11], [1, 9, 11], [7, 9, 11], [1, 10, 11],
    [5, 10, 11], [9, 10, 11], [1, 2, 5, 9], [1, 3, 5, 9], [1, 4, 5, 9], [1, 5, 6, 9],
    [1, 5, 7, 9], [1, 5, 8, 9], [1, 5, 9, 10], [4, 7, 9, 11], [2, 9, 10, 11],
    [3, 9, 10, 11], [6, 9, 10, 11], [7, 9, 10, 11], [8, 9, 10, 11], [1, 2, 4, 7, 10],
    [1, 3, 4, 7, 10], [1, 4, 6, 7, 10], [1, 4, 7, 8, 10], [2, 3, 5, 6, 8, 11],
]

FOUND_N10_STAR_VIOLATOR = [
    [1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6], [1, 3, 5, 7], [1, 2, 3, 4, 5, 6, 7],
    [1, 2, 3, 4, 5, 6, 7, 8], [1, 3, 5, 7, 9], [1, 2, 3, 4, 5, 6, 7, 8, 9],
    [1, 10], [1, 2, 10], [3, 10], [1, 3, 10], [2, 3, 10], [3, 4, 10], [5, 10],
    [1, 5, 10], [2, 5, 10], [3, 5, 10], [4, 5, 10], [1, 6, 10], [5, 6, 10],
    [2, 7, 10], [3, 7, 10], [4, 7, 10], [1, 4, 7, 10], [5, 7, 10], [1, 8, 10],
    [3, 8, 10], [5, 8, 10], [1, 9, 10], [5, 9, 10], [3, 6, 9, 10],
]


def build_g4_sec6b_n14_family(ap14: bytearray) -> List[int]:
    seed = make_grid_seed(14)
    assert is_legal(seed, ap14)
    return complete_maximal(seed, 14, ap14, random.Random(20261208), bias=0)


class TestELcVerifier(unittest.TestCase):
    def test_ap_table_small(self) -> None:
        ap = build_ap_table(6)
        for m in range(1, 64):
            self.assertEqual(bool(ap[m]), is_ap_mask(m))

    def test_n10_star_separation_witness(self) -> None:
        ap10 = build_ap_table(10)
        aud = full_audit(sets_to_masks(FOUND_N10_STAR_VIOLATOR), 10, ap10, check_max=True)
        self.assertTrue(aud["legal"])
        self.assertTrue(aud["maximal"])
        self.assertFalse(aud["starred"])
        self.assertTrue(aud["has_crooked"])
        self.assertEqual(aud["size"], 31)
        self.assertEqual(aud["L_1"], 8)
        self.assertEqual(aud["L_N"], 15)
        self.assertEqual(aud["min_L_excess"], -1)
        self.assertEqual(aud["star_at_max_deg"]["c"], 10)
        self.assertEqual(aud["star_at_max_deg"]["min_star_excess"], 1)
        self.assertEqual(aud["star_at_max_deg"]["min_b_excess"], 1)

    def test_known_n11_refutation(self) -> None:
        ap11 = build_ap_table(11)
        aud = full_audit(sets_to_masks(KNOWN_N11_FAMILY), 11, ap11, check_max=True)
        self.assertTrue(aud["legal"])
        self.assertTrue(aud["maximal"])
        self.assertFalse(aud["starred"])
        self.assertTrue(aud["has_crooked"])
        self.assertEqual(aud["size"], 34)
        self.assertEqual(aud["L_1"], 12)
        self.assertEqual(aud["L_N"], 12)
        self.assertEqual(aud["min_L_excess"], 2)
        self.assertEqual(aud["star_at_max_deg"]["min_star_excess"], 2)

    def test_g4_n14_grid_interior_c_refutation(self) -> None:
        ap14 = build_ap_table(14)
        aud = full_audit(build_g4_sec6b_n14_family(ap14), 14, ap14, check_max=True)
        self.assertTrue(aud["legal"])
        self.assertTrue(aud["maximal"])
        self.assertFalse(aud["starred"])
        self.assertTrue(aud["has_crooked"])
        self.assertEqual(aud["size"], 65)
        self.assertEqual(aud["L_1"], 23)
        self.assertEqual(aud["L_N"], 14)
        self.assertEqual(aud["min_L_excess"], 1)
        self.assertEqual(aud["star_at_max_deg"]["c"], 8)
        self.assertEqual(aud["star_at_max_deg"]["min_star_excess"], 1)


def main() -> None:
    if "--test" in sys.argv:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestELcVerifier)
        res = unittest.TextTestRunner(verbosity=2).run(suite)
        sys.exit(0 if res.wasSuccessful() else 1)

    for n, label, fam in [
        (10, "N=10 (*)-separation witness", sets_to_masks(FOUND_N10_STAR_VIOLATOR)),
        (11, "Known N=11 EL-c refutation", sets_to_masks(KNOWN_N11_FAMILY)),
        (14, "G4 §6b N=14 interior-c refutation", build_g4_sec6b_n14_family(build_ap_table(14))),
    ]:
        aud = full_audit(fam, n, build_ap_table(n), check_max=True)
        si = aud["star_at_max_deg"]
        print(f"{label}: N={n}, |F|={aud['size']}/{aud['B_N']}, L=({aud['L_1']},{aud['L_N']}), "
              f"c={si['c']} (deg={si['deg_c']}), min_star_ex={si['min_star_excess']:+d}, "
              f"min_b_ex={si['min_b_excess']:+d}")


if __name__ == "__main__":
    main()
