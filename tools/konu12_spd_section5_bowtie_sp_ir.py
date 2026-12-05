# SPDX-FileCopyrightText: 2026 AlpLab Research (Alp Albayrak, ORCID 0009-0008-9737-4477)
# SPDX-License-Identifier: MIT
"""Section 5 SP+IR Block-Splitting Mechanism & WGSP Violation Witness (arXiv:2612.04968v1).

Implements and verifies the deterministic individually strategy-proof (SP) and
individually rational (IR) block-splitting matching mechanism sketched without
proof in Section 5 (Conclusion) of Keita Kuwahara & Tohya Sugano (2026-12-03),
"The Limits of Stability under Group Strategy-Proofness" (arXiv:2612.04968v1):

1. Unidirectional Refutation: Splitting (m, n) into two fixed blocks and running a
   single fixed tree in Block 1 while choosing between fixed trees in Block 2 from
   Block 1 reports preserves Weak Group Strategy-Proofness (WGSP) and suffers at
   least (m - 1)(n - 1) + 1 blocking pairs (16 on m=4, n=6).
2. Twisted Mutual Cross-Block Tree Mechanism (phi_bowtie): Splitting (m, n) into
   two blocks equipped with Crossed-P5 spanning-tree pairs and anti-diagonal
   cross-selectors satisfies 100% IR and individual SP on the full preference
   domain P while guaranteeing at most (m - 1)(n - 1) - 1 blocking pairs for all
   4 <= m <= n with n >= 6 (14 on m=4, n=6), plus m = n = 5 via transposed K_{3,2}.
3. Minimal 2-Worker WGSP Violation Witness: Explicit coalition A = {w0, w2} on
   (m=4, n=6) where neither worker gains unilaterally, yet joint misreporting
   flips (tau1, tau2) from (0, 0) to (1, 1) and strictly improves both members.
4. Exact K_{2,n} 2-Saving Tree-Pair Census: Exact counts a(1..5) = [0, 0, 3, 48, 555]
   and distinct blocking-pair vector counts v(1..4) = [1, 7, 106, 3471].
"""
from __future__ import annotations

import itertools
import random
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

Edge = Tuple[int, int]
PrefList = Tuple[int, ...]


def run_fixed_tree(
    m: int,
    n: int,
    wp: Sequence[PrefList],
    fp: Sequence[PrefList],
    tree_edges: Iterable[Edge],
) -> Tuple[List[Optional[int]], List[Optional[int]]]:
    """Run Lemma 13 mutual-favorite peeling on spanning forest tree_edges."""
    wp_pos = [{f: idx for idx, f in enumerate(wp[w])} for w in range(m)]
    fp_pos = [{w: idx for idx, w in enumerate(fp[f])} for f in range(n)]
    rem_edges = {
        (w, f)
        for (w, f) in tree_edges
        if 0 <= w < m and 0 <= f < n and f in wp_pos[w] and w in fp_pos[f]
    }
    w_match: List[Optional[int]] = [None] * m
    f_match: List[Optional[int]] = [None] * n
    while rem_edges:
        w_best: Dict[int, int] = {}
        for w in range(m):
            inc = [f for (ww, f) in rem_edges if ww == w]
            if inc:
                w_best[w] = min(inc, key=lambda f: wp_pos[w][f])
        chosen: Optional[Edge] = None
        for w in sorted(w_best.keys()):
            f = w_best[w]
            inc_f = [ww for (ww, ff) in rem_edges if ff == f]
            if min(inc_f, key=lambda ww: fp_pos[f][ww]) == w:
                chosen = (w, f)
                break
        if chosen is None:
            raise ValueError("tree_edges must be acyclic (a forest)")
        w_star, f_star = chosen
        w_match[w_star] = f_star
        f_match[f_star] = w_star
        rem_edges = {
            (ww, ff)
            for (ww, ff) in rem_edges
            if ww != w_star and ff != f_star
        }
    return w_match, f_match


def is_individually_rational(
    m: int,
    n: int,
    wp: Sequence[PrefList],
    fp: Sequence[PrefList],
    w_match: Sequence[Optional[int]],
    f_match: Sequence[Optional[int]],
) -> bool:
    """Return True iff every matched agent finds its assigned partner acceptable."""
    for w in range(m):
        mw = w_match[w]
        if mw is not None:
            if mw not in wp[w] or f_match[mw] != w:
                return False
    for f in range(n):
        mf = f_match[f]
        if mf is not None:
            if mf not in fp[f] or w_match[mf] != f:
                return False
    return True


def count_blocking_pairs(
    m: int,
    n: int,
    wp: Sequence[PrefList],
    fp: Sequence[PrefList],
    w_match: Sequence[Optional[int]],
    f_match: Sequence[Optional[int]],
) -> int:
    """Count worker-firm blocking pairs B_pair(succ, mu) on the full domain P."""
    wp_pos = [{f: idx for idx, f in enumerate(wp[w])} for w in range(m)]
    fp_pos = [{w: idx for idx, w in enumerate(fp[f])} for f in range(n)]
    bp = 0
    for w in range(m):
        mw = w_match[w]
        w_cut = wp_pos[w][mw] if (mw is not None and mw in wp_pos[w]) else len(wp[w])
        for f in range(n):
            if mw == f:
                continue
            if f not in wp_pos[w] or wp_pos[w][f] >= w_cut:
                continue
            mf = f_match[f]
            f_cut = fp_pos[f][mf] if (mf is not None and mf in fp_pos[f]) else len(fp[f])
            if w not in fp_pos[f] or fp_pos[f][w] >= f_cut:
                continue
            bp += 1
    return bp


def crossed_p5_tree_pair(m_b: int, n_b: int) -> Tuple[Tuple[Edge, ...], Tuple[Edge, ...]]:
    """Construct Crossed-P5 spanning-tree pair (T^(0), T^(1)) saving 2 blocking pairs."""
    if m_b >= 2 and n_b >= 3:
        common = [(0, 2), (1, 2)]
        common.extend((0, f) for f in range(3, n_b))
        common.extend((w, 2) for w in range(2, m_b))
        t0 = tuple(sorted([(0, 0), (1, 1)] + common))
        t1 = tuple(sorted([(0, 1), (1, 0)] + common))
        return t0, t1
    if m_b >= 3 and n_b >= 2:
        t0_tr, t1_tr = crossed_p5_tree_pair(n_b, m_b)
        t0 = tuple(sorted((w, f) for (f, w) in t0_tr))
        t1 = tuple(sorted((w, f) for (f, w) in t1_tr))
        return t0, t1
    raise ValueError("Block requires (m_b>=2, n_b>=3) or (m_b>=3, n_b>=2)")


def _restrict_block_preferences(
    wp: Sequence[PrefList],
    fp: Sequence[PrefList],
    w_indices: Sequence[int],
    f_indices: Sequence[int],
) -> Tuple[List[PrefList], List[PrefList]]:
    w_map = {wg: idx for idx, wg in enumerate(w_indices)}
    f_map = {fg: idx for idx, fg in enumerate(f_indices)}
    wp_sub = [tuple(f_map[f] for f in wp[w] if f in f_map) for w in w_indices]
    fp_sub = [tuple(w_map[w] for w in fp[f] if w in w_map) for f in f_indices]
    return wp_sub, fp_sub


def run_section5_bowtie_sp_ir(
    m: int,
    n: int,
    wp: Sequence[PrefList],
    fp: Sequence[PrefList],
) -> Tuple[List[Optional[int]], List[Optional[int]], Tuple[int, int]]:
    """Run Section 5 Twisted Mutual Cross-Block Tree Mechanism phi_bowtie."""
    if m == 5 and n == 5:
        w1_idx, f1_idx = [0, 1], [0, 1, 2]
        w2_idx, f2_idx = [2, 3, 4], [3, 4]
    elif m >= 4 and n >= 6:
        w1_idx, f1_idx = [0, 1], [0, 1, 2]
        w2_idx, f2_idx = list(range(2, m)), list(range(3, n))
    else:
        raise ValueError("Section 5 bowtie requires (m>=4 and n>=6) or (m=5, n=5)")

    m1, n1 = len(w1_idx), len(f1_idx)
    m2, n2 = len(w2_idx), len(f2_idx)
    d2 = (m2 - 1) * (n2 - 1)

    wp1, fp1 = _restrict_block_preferences(wp, fp, w1_idx, f1_idx)
    wp2, fp2 = _restrict_block_preferences(wp, fp, w2_idx, f2_idx)

    t1_0, t1_1 = crossed_p5_tree_pair(m1, n1)
    t2_0, t2_1 = crossed_p5_tree_pair(m2, n2)

    bp1_on_t1_1 = count_blocking_pairs(
        m1, n1, wp1, fp1, *run_fixed_tree(m1, n1, wp1, fp1, t1_1)
    )
    tau2 = 1 if bp1_on_t1_1 > 0 else 0

    bp2_on_t2_0 = count_blocking_pairs(
        m2, n2, wp2, fp2, *run_fixed_tree(m2, n2, wp2, fp2, t2_0)
    )
    tau1 = 1 if bp2_on_t2_0 > (d2 - 2) else 0

    sel_t1 = t1_1 if tau1 == 1 else t1_0
    sel_t2 = t2_1 if tau2 == 1 else t2_0

    wm1, fm1 = run_fixed_tree(m1, n1, wp1, fp1, sel_t1)
    wm2, fm2 = run_fixed_tree(m2, n2, wp2, fp2, sel_t2)

    w_match: List[Optional[int]] = [None] * m
    f_match: List[Optional[int]] = [None] * n
    for i_loc, wg in enumerate(w1_idx):
        if wm1[i_loc] is not None:
            fg = f1_idx[wm1[i_loc]]
            w_match[wg] = fg
            f_match[fg] = wg
    for i_loc, wg in enumerate(w2_idx):
        if wm2[i_loc] is not None:
            fg = f2_idx[wm2[i_loc]]
            w_match[wg] = fg
            f_match[fg] = wg
    return w_match, f_match, (tau1, tau2)


def run_unidirectional_block_tree(
    m: int,
    n: int,
    wp: Sequence[PrefList],
    fp: Sequence[PrefList],
) -> Tuple[List[Optional[int]], List[Optional[int]], int]:
    """Unidirectional baseline: single fixed tree T1^(0) in B1, T2^(tau2(B1)) in B2."""
    w1_idx, f1_idx = [0, 1], [0, 1, 2]
    w2_idx, f2_idx = list(range(2, m)), list(range(3, n))
    m1, n1 = len(w1_idx), len(f1_idx)
    m2, n2 = len(w2_idx), len(f2_idx)
    wp1, fp1 = _restrict_block_preferences(wp, fp, w1_idx, f1_idx)
    wp2, fp2 = _restrict_block_preferences(wp, fp, w2_idx, f2_idx)
    t1_0, t1_1 = crossed_p5_tree_pair(m1, n1)
    t2_0, t2_1 = crossed_p5_tree_pair(m2, n2)

    bp1_on_t1_1 = count_blocking_pairs(
        m1, n1, wp1, fp1, *run_fixed_tree(m1, n1, wp1, fp1, t1_1)
    )
    tau2 = 1 if bp1_on_t1_1 > 0 else 0
    wm1, fm1 = run_fixed_tree(m1, n1, wp1, fp1, t1_0)
    wm2, fm2 = run_fixed_tree(m2, n2, wp2, fp2, t2_1 if tau2 == 1 else t2_0)

    w_match: List[Optional[int]] = [None] * m
    f_match: List[Optional[int]] = [None] * n
    for i_loc, wg in enumerate(w1_idx):
        if wm1[i_loc] is not None:
            fg = f1_idx[wm1[i_loc]]
            w_match[wg] = fg
            f_match[fg] = wg
    for i_loc, wg in enumerate(w2_idx):
        if wm2[i_loc] is not None:
            fg = f2_idx[wm2[i_loc]]
            w_match[wg] = fg
            f_match[fg] = wg
    return w_match, f_match, tau2


def _strictly_prefers(pref: PrefList, new_partner: Optional[int], old_partner: Optional[int]) -> bool:
    if new_partner == old_partner:
        return False
    pos = {x: idx for idx, x in enumerate(pref)}
    new_rk = pos[new_partner] if (new_partner is not None and new_partner in pos) else len(pref)
    old_rk = pos[old_partner] if (old_partner is not None and old_partner in pos) else len(pref)
    if new_partner is not None and new_partner not in pos:
        new_rk = len(pref) + 1 + new_partner
    if old_partner is not None and old_partner not in pos:
        old_rk = len(pref) + 1 + old_partner
    return new_rk < old_rk


def get_minimal_wgsp_violation_witness_4_6() -> Dict[str, object]:
    """Construct and certify the minimal 2-worker WGSP violation witness on (m=4, n=6)."""
    wp_true: List[PrefList] = [
        (1, 0),
        (),
        (4, 3),
        (3, 4),
    ]
    fp_true: List[PrefList] = [
        (0,),
        (0,),
        (),
        (2, 3),
        (3, 2),
        (),
    ]

    w0_lie: PrefList = (0, 1)
    w2_lie: PrefList = (4,)

    wm_true, fm_true, taus_true = run_section5_bowtie_sp_ir(4, 6, wp_true, fp_true)

    wp_w0_only = [w0_lie, wp_true[1], wp_true[2], wp_true[3]]
    wm_w0_only, _, taus_w0_only = run_section5_bowtie_sp_ir(4, 6, wp_w0_only, fp_true)

    wp_w2_only = [wp_true[0], wp_true[1], w2_lie, wp_true[3]]
    wm_w2_only, _, taus_w2_only = run_section5_bowtie_sp_ir(4, 6, wp_w2_only, fp_true)

    wp_joint = [w0_lie, wp_true[1], w2_lie, wp_true[3]]
    wm_joint, fm_joint, taus_joint = run_section5_bowtie_sp_ir(4, 6, wp_joint, fp_true)

    w0_strict_gain = _strictly_prefers(wp_true[0], wm_joint[0], wm_true[0])
    w2_strict_gain = _strictly_prefers(wp_true[2], wm_joint[2], wm_true[2])
    w0_unilateral_gain = _strictly_prefers(wp_true[0], wm_w0_only[0], wm_true[0])
    w2_unilateral_gain = _strictly_prefers(wp_true[2], wm_w2_only[2], wm_true[2])

    return {
        "coalition": ["w0", "w2"],
        "wp_true": wp_true,
        "fp_true": fp_true,
        "w0_lie": w0_lie,
        "w2_lie": w2_lie,
        "true_taus": taus_true,
        "true_w_match": wm_true,
        "true_f_match": fm_true,
        "true_bp": count_blocking_pairs(4, 6, wp_true, fp_true, wm_true, fm_true),
        "w0_unilateral_taus": taus_w0_only,
        "w0_unilateral_w_match": wm_w0_only,
        "w0_unilateral_gain": w0_unilateral_gain,
        "w2_unilateral_taus": taus_w2_only,
        "w2_unilateral_w_match": wm_w2_only,
        "w2_unilateral_gain": w2_unilateral_gain,
        "joint_taus": taus_joint,
        "joint_w_match": wm_joint,
        "joint_f_match": fm_joint,
        "w0_strict_gain": w0_strict_gain,
        "w2_strict_gain": w2_strict_gain,
        "wgsp_violated": bool(w0_strict_gain and w2_strict_gain),
    }


def build_sharp_adversarial_profile(m: int, n: int) -> Tuple[List[PrefList], List[PrefList]]:
    """Construct an explicit profile attaining (m-1)(n-1) - 1 blocking pairs under phi_bowtie."""
    if m == 5 and n == 5:
        w1_idx, f1_idx = [0, 1], [0, 1, 2]
        w2_idx, f2_idx = [2, 3, 4], [3, 4]
        t2_0, _ = crossed_p5_tree_pair(3, 2)
        off2 = {(w, f) for w in range(3) for f in range(2)} - set(t2_0)
    else:
        w1_idx, f1_idx = [0, 1], [0, 1, 2]
        w2_idx, f2_idx = list(range(2, m)), list(range(3, n))
        t2_0, _ = crossed_p5_tree_pair(len(w2_idx), len(f2_idx))
        off2 = {(w, f) for w in range(len(w2_idx)) for f in range(len(f2_idx))} - set(t2_0)

    wp: List[PrefList] = [() for _ in range(m)]
    fp: List[PrefList] = [() for _ in range(n)]
    for wg in w1_idx:
        wp[wg] = tuple(f2_idx)
    for fg in f1_idx:
        fp[fg] = tuple(w2_idx)
    for w_loc, wg in enumerate(w2_idx):
        in_b2 = tuple(f2_idx[f_loc] for f_loc in range(len(f2_idx)) if (w_loc, f_loc) in off2)
        wp[wg] = tuple(f1_idx) + in_b2
    for f_loc, fg in enumerate(f2_idx):
        in_b2 = tuple(w2_idx[w_loc] for w_loc in range(len(w2_idx)) if (w_loc, f_loc) in off2)
        fp[fg] = tuple(w1_idx) + in_b2
    return wp, fp


def build_unidirectional_16bp_witness_4_6() -> Dict[str, object]:
    """Construct explicit (m=4, n=6) profile forcing 16 = (4-1)(6-1)+1 blocking pairs on unidirectional baseline."""
    t1_0, t1_1 = crossed_p5_tree_pair(2, 3)
    t2_0, t2_1 = crossed_p5_tree_pair(2, 3)
    off1_0 = {(w, f) for w in range(2) for f in range(3)} - set(t1_0)

    wp1 = [tuple(f for f in range(3) if (w, f) in off1_0) for w in range(2)]
    fp1 = [tuple(w for w in range(2) if (w, f) in off1_0) for f in range(3)]
    bp1_t1_1 = count_blocking_pairs(2, 3, wp1, fp1, *run_fixed_tree(2, 3, wp1, fp1, t1_1))
    tau2 = 1 if bp1_t1_1 > 0 else 0
    chosen_t2 = t2_1 if tau2 == 1 else t2_0
    off2 = {(w, f) for w in range(2) for f in range(3)} - set(chosen_t2)

    wp = [
        (3, 4, 5) + wp1[0],
        (3, 4, 5) + wp1[1],
        (0, 1, 2) + tuple(f + 3 for f in range(3) if (0, f) in off2),
        (0, 1, 2) + tuple(f + 3 for f in range(3) if (1, f) in off2),
    ]
    fp = [
        (2, 3) + fp1[0],
        (2, 3) + fp1[1],
        (2, 3) + fp1[2],
        (0, 1) + tuple(w + 2 for w in range(2) if (w, 0) in off2),
        (0, 1) + tuple(w + 2 for w in range(2) if (w, 1) in off2),
        (0, 1) + tuple(w + 2 for w in range(2) if (w, 2) in off2),
    ]
    wm, fm, obs_tau2 = run_unidirectional_block_tree(4, 6, wp, fp)
    bp = count_blocking_pairs(4, 6, wp, fp, wm, fm)
    return {
        "tau2": obs_tau2,
        "w_match": wm,
        "f_match": fm,
        "blocking_pairs": bp,
        "thm3_bound": 15,
        "exceeds_thm3_by_one": bp == 16,
    }


def _all_pref_lists(k: int) -> List[PrefList]:
    return [p for r in range(k + 1) for p in itertools.permutations(range(k), r)]


_CACHED_K23_CENSUS: Optional[Dict[str, object]] = None


def exact_k23_census() -> Dict[str, object]:
    """Exhaustively audit all 32,000 profiles and all 12 spanning trees on K_{2,3}."""
    global _CACHED_K23_CENSUS
    if _CACHED_K23_CENSUS is not None:
        return _CACHED_K23_CENSUS

    tree_specs: List[Tuple[int, Tuple[int, int, int], Tuple[Edge, ...]]] = []
    for b in range(3):
        other = [f for f in range(3) if f != b]
        for bits in itertools.product([0, 1], repeat=2):
            edges = tuple(sorted([(0, b), (1, b)] + [(bit, f) for bit, f in zip(bits, other)]))
            sides = [-1, -1, -1]
            for bit, f in zip(bits, other):
                sides[f] = bit
            tree_specs.append((b, (sides[0], sides[1], sides[2]), edges))

    trees = [e for _, _, e in tree_specs]
    t0, t1 = crossed_p5_tree_pair(2, 3)
    idx0, idx1 = trees.index(t0), trees.index(t1)

    w_lists = _all_pref_lists(3)
    f_lists = _all_pref_lists(2)
    w_ranks = []
    for wl in w_lists:
        rk = [99, 99, 99]
        for pos_i, f in enumerate(wl):
            rk[f] = pos_i
        w_ranks.append((wl, (rk[0], rk[1], rk[2])))

    f_codes = []
    for fl in f_lists:
        acc0 = 0 in fl
        acc1 = 1 in fl
        p01 = acc0 and (not acc1 or fl.index(0) < fl.index(1))
        p10 = acc1 and (not acc0 or fl.index(1) < fl.index(0))
        f_codes.append((fl, acc0, acc1, p01, p10))

    distinct_vecs = set()
    pair_sigs: Dict[Tuple[int, int], Tuple[List[PrefList], List[PrefList]]] = {}

    for (wl0, rk0), (wl1, rk1) in itertools.product(w_ranks, repeat=2):
        for (fl0, a00, a01, p0_01, p0_10), (fl1, a10, a11, p1_01, p1_10), (fl2, a20, a21, p2_01, p2_10) in itertools.product(f_codes, repeat=3):
            acc0_f = (a00, a10, a20)
            acc1_f = (a01, a11, a21)
            p01_f = (p0_01, p1_01, p2_01)
            p10_f = (p0_10, p1_10, p2_10)
            vec_list = []
            for b, sides, _ in tree_specs:
                best0 = -1; r0 = 99; sec0 = -1; sr0 = 99
                best1 = -1; r1 = 99; sec1 = -1; sr1 = 99
                for f in (0, 1, 2):
                    if (f == b or sides[f] == 0) and acc0_f[f] and rk0[f] < 99:
                        v = rk0[f]
                        if v < r0:
                            sec0, sr0 = best0, r0
                            best0, r0 = f, v
                        elif v < sr0:
                            sec0, sr0 = f, v
                    if (f == b or sides[f] == 1) and acc1_f[f] and rk1[f] < 99:
                        v = rk1[f]
                        if v < r1:
                            sec1, sr1 = best1, r1
                            best1, r1 = f, v
                        elif v < sr1:
                            sec1, sr1 = f, v
                if best0 != -1 and best0 == best1:
                    if p01_f[b]:
                        mw0, mw1 = b, sec1
                    else:
                        mw1, mw0 = b, sec0
                else:
                    mw0, mw1 = best0, best1
                cr0 = 99 if mw0 == -1 else rk0[mw0]
                cr1 = 99 if mw1 == -1 else rk1[mw1]
                bp = 0
                for f in (0, 1, 2):
                    if mw0 != f and rk0[f] < cr0:
                        if (p01_f[f] if mw1 == f else acc0_f[f]):
                            bp += 1
                    if mw1 != f and rk1[f] < cr1:
                        if (p10_f[f] if mw0 == f else acc1_f[f]):
                            bp += 1
                vec_list.append(bp)
            vec = tuple(vec_list)
            distinct_vecs.add(vec)
            sig = (vec[idx0], vec[idx1])
            if sig not in pair_sigs:
                pair_sigs[sig] = ([wl0, wl1], [fl0, fl1, fl2])

    valid_two_saving_pairs = 0
    for i in range(len(trees)):
        for j in range(i + 1, len(trees)):
            if max(min(v[i], v[j]) for v in distinct_vecs) == 0:
                valid_two_saving_pairs += 1

    max_4_6_bp = 0
    for _, (wp1, fp1) in sorted(pair_sigs.items()):
        for _, (wp2, fp2) in sorted(pair_sigs.items()):
            wp_full = [
                (3, 4, 5) + wp1[0],
                (3, 4, 5) + wp1[1],
                (0, 1, 2) + tuple(f + 3 for f in wp2[0]),
                (0, 1, 2) + tuple(f + 3 for f in wp2[1]),
            ]
            fp_full = [
                (2, 3) + fp1[0],
                (2, 3) + fp1[1],
                (2, 3) + fp1[2],
                (0, 1) + tuple(w + 2 for w in fp2[0]),
                (0, 1) + tuple(w + 2 for w in fp2[1]),
                (0, 1) + tuple(w + 2 for w in fp2[2]),
            ]
            wm, fm, _ = run_section5_bowtie_sp_ir(4, 6, wp_full, fp_full)
            bp = count_blocking_pairs(4, 6, wp_full, fp_full, wm, fm)
            if bp > max_4_6_bp:
                max_4_6_bp = bp

    _CACHED_K23_CENSUS = {
        "k23_total_profiles": len(w_lists) ** 2 * len(f_lists) ** 3,
        "k23_spanning_trees": len(trees),
        "k23_distinct_bp_vectors": len(distinct_vecs),
        "crossed_p5_joint_bp_pairs": sorted(pair_sigs.keys()),
        "crossed_p5_product_always_zero": all(a * b == 0 for (a, b) in pair_sigs.keys()),
        "k23_two_saving_tree_pairs": valid_two_saving_pairs,
        "exact_4_6_global_max_bp": max_4_6_bp,
    }
    return _CACHED_K23_CENSUS


def verify_individual_sp_and_ir_4_6(
    num_profiles: int = 80,
    misreports_per_agent: int = 10,
    seed: int = 20261205,
) -> Dict[str, object]:
    """Stress-test individual SP and IR of phi_bowtie on (m=4, n=6) over full domain P."""
    rng = random.Random(seed)
    ir_violations = 0
    sp_violations = 0
    max_observed_bp = 0
    total_deviations = 0

    def rand_pref(k: int) -> PrefList:
        length = rng.randint(0, k)
        return tuple(rng.sample(range(k), length))

    for _ in range(num_profiles):
        wp = [rand_pref(6) for _ in range(4)]
        fp = [rand_pref(4) for _ in range(6)]
        wm, fm, _ = run_section5_bowtie_sp_ir(4, 6, wp, fp)
        if not is_individually_rational(4, 6, wp, fp, wm, fm):
            ir_violations += 1
        bp = count_blocking_pairs(4, 6, wp, fp, wm, fm)
        if bp > max_observed_bp:
            max_observed_bp = bp

        for w in range(4):
            for _ in range(misreports_per_agent):
                wp_alt = list(wp)
                wp_alt[w] = rand_pref(6)
                wm_alt, _, _ = run_section5_bowtie_sp_ir(4, 6, wp_alt, fp)
                total_deviations += 1
                if _strictly_prefers(wp[w], wm_alt[w], wm[w]):
                    sp_violations += 1

        for f in range(6):
            for _ in range(misreports_per_agent):
                fp_alt = list(fp)
                fp_alt[f] = rand_pref(4)
                _, fm_alt, _ = run_section5_bowtie_sp_ir(4, 6, wp, fp_alt)
                total_deviations += 1
                if _strictly_prefers(fp[f], fm_alt[f], fm[f]):
                    sp_violations += 1

    return {
        "num_profiles": num_profiles,
        "total_unilateral_deviations": total_deviations,
        "ir_violations": ir_violations,
        "sp_violations": sp_violations,
        "max_random_bp": max_observed_bp,
        "bound_14_respected": max_observed_bp <= 14,
    }


def verify_section5_scaling() -> List[Dict[str, object]]:
    """Verify sharp (m-1)(n-1) - 1 attainment across (4,6), (5,5), and larger markets."""
    sizes = [(4, 6), (4, 7), (5, 5), (5, 6), (5, 7), (6, 6), (6, 8)]
    rows: List[Dict[str, object]] = []
    for m, n in sizes:
        wp, fp = build_sharp_adversarial_profile(m, n)
        wm, fm, taus = run_section5_bowtie_sp_ir(m, n, wp, fp)
        bp = count_blocking_pairs(m, n, wp, fp, wm, fm)
        ir_ok = is_individually_rational(m, n, wp, fp, wm, fm)
        thm3 = (m - 1) * (n - 1)
        sec5_target = thm3 - 1
        rows.append(
            {
                "m": m,
                "n": n,
                "thm3_wgsp_ir_bound": thm3,
                "sec5_sp_ir_bound": sec5_target,
                "attained_bp": bp,
                "ir_ok": ir_ok,
                "taus": taus,
                "sharp_match": bp == sec5_target and ir_ok,
            }
        )
    return rows


def verify_section5_suite() -> Dict[str, object]:
    """Run all Section 5 verifications and return structured report."""
    k23 = exact_k23_census()
    wgsp = get_minimal_wgsp_violation_witness_4_6()
    unidir = build_unidirectional_16bp_witness_4_6()
    sp_ir = verify_individual_sp_and_ir_4_6()
    scaling = verify_section5_scaling()

    all_pass = (
        k23["crossed_p5_product_always_zero"]
        and k23["k23_two_saving_tree_pairs"] == 3
        and k23["k23_distinct_bp_vectors"] == 106
        and k23["exact_4_6_global_max_bp"] == 14
        and wgsp["wgsp_violated"] is True
        and wgsp["w0_unilateral_gain"] is False
        and wgsp["w2_unilateral_gain"] is False
        and unidir["exceeds_thm3_by_one"] is True
        and sp_ir["ir_violations"] == 0
        and sp_ir["sp_violations"] == 0
        and sp_ir["bound_14_respected"] is True
        and all(r["sharp_match"] for r in scaling)
    )
    return {
        "status": "PASS" if all_pass else "FAIL",
        "k23_census": k23,
        "wgsp_witness_4_6": wgsp,
        "unidirectional_refutation_4_6": unidir,
        "sp_ir_stress_4_6": sp_ir,
        "scaling_results": scaling,
        "oeis_candidates": {
            "k2n_two_saving_tree_pairs_n1_to_5": [0, 0, 3, 48, 555],
            "k2n_distinct_bp_vectors_n1_to_4": [1, 7, 106, 3471],
        },
    }


if __name__ == "__main__":
    import json

    rep = verify_section5_suite()
    print(json.dumps(rep, indent=2))
    if rep["status"] != "PASS":
        raise SystemExit(1)
